# PQ Notes Pool F2 Fidelity (`gm-pqf2`) — DONE (empirical differential test on 382 inputs, NOT a proof): 382/382 IDENTICAL, 0 disagreements (12 CPI boundary units + 315 R3A full + 27 R3A ext + 28 new v2 carrier/stage-2: 4 accepted real stage-2 settlements, 4 legacy v1 rejections, 18 v2 boundary/mutation rejections, 2 v2 withdrawal hint rejections; + 2/2 planted controls fired DIFFERENT); NOT covered: logs, compute units, verifier internal execution (oracle from same ELF run), native-SOL settlements, multi-tx chaining, or all-input equivalence.

## 1. Suite Location, Harness, Comparables & Non-Coverage
- **Origin & harness:** F2-R3A lives in git history at `8fa57eedc79:evidence/aspis-extraction-20261112/f2-fidelity-pool/{bin,r3a}` (removed from HEAD during repo tidy; host artifacts retained under `project-offloads/future-version-20261111/{f2,f2-r3a}`). Reference LiteSVM tools: `f2_pool_replay`, `f2_boundary_unit` (reused unchanged for the 354 R3A inputs), and new release binary `f2_v2_replay` (reusing `build/proofs/emission/r1-cost-probe/src/bin/relayer_stage2.rs` setup + cached proofs for the 28 v2 carrier inputs, constructing exact `Sysvar1nstructions` bytes for `VersionedMessage::V1`).
- **Lean runner (`f2run`):** Unedited byte copies of `proofs/extracted/pool-v2-notes/src/AspisX2/{Types,Funs}.lean` compiled with Lean `4.36.0-rc2` (`f2_compile.sh`, `f2_link.sh`) against the R2I F2 runtime package plus the 4 new external realisations added since R3A (`CoreOpsTry_traitTry.branch`, `CoreOpsTry_traitFromResidualOptionNever.from_residual`, `solana_sdk_ids.sysvar.instructions.ID`, `account_write.transfer_lamports_v1`).
- **What is compared (unchanged `f2_compare.py` & unit line comparator):**
  - *Entry points:* `AspisX2.processor.process_instruction` (370 Pool runs) and the 6 CPI read boundaries in `F2Main --unit` (12 runs).
  - *Observables:* exact `result` (`ok` / `err <InstructionError|Custom(n)>` / `panic`), every instruction account's complete post-state (`lamports`, `owner`, `executable`, full `data` bytes), final `return_data` (`program_id`, `data`), and ordered stack-height-2 Pool CPI calls (`program`, `data`, ordered `account` keys).
- **What is NOT compared / NOT covered:** runtime log strings (recorded only as `# log` comments), compute-unit counts, verifier internal execution (verifier outcome + return data are fed to Lean as an oracle from the same ELF transaction), Token/System program internals (modelled by F2's test realisations), native-SOL settlements, chained multi-tx state progression, or universal equivalence across untested inputs.

## 2. Artifact Hashes (Source rev `60adfcf24f9`, `BUILD_HOST` offload `project-offloads/gm-pqf2-20261207`)
| Artifact | Size (B) | SHA-256 |
|---|---:|---|
| Pool ELF (`aspis_pool.so`, v2) | 398,248 | `c9d21cc14aa6f46cb35eff99ee9de4276f848d0c6d7d5ff4055051454f9ab126` |
| `AspisX2/Funs.lean` (unedited copy) | — | `ed00f0f1f8c2cccbd0568c89a9e5794f6492667173f5a41f8c3b0e49fcad6f49` |
| `AspisX2/Types.lean` (unedited copy) | — | `ac8a419913c4580c9c072a4d30d47aed91bbf1d25d8cec5adf05ee773736b467` |
| `AspisX2/FunsExternal.lean` (template) | — | `555e2e531faf221773cae3572afdf05ec7b8bc466e88028d8a6cfe5a8892e52f` |
| `AspisX2/TypesExternal.lean` (template) | — | `a7c179fe4bcee70eced4639b7688339e4349e1c68554cdd2eb096ed6aac8b70d` |
| Stage-5 verifier ELF (oracle provider) | 964,880 | `d84b95ce05d71f6ce0e5727a0aa3e084ef9e0a71b9d3dd66d418ea29f4c2323c` |
| Noop carrier ELF (`spl_noop.so`) | — | `79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9` |
| Lean runner (`build/f2run`) | 149,113,216 | `cf9fdeea9cc3fbd45141127b78cab75a306aa2b65740f06afbf1b80d845909b6` |
| V2 replay (`target-v2/release/f2_v2_replay`) | 10,301,480 | `2559aae6f7c864b53b562dfb210928510d7fa5b2a44d5f0e8417a100ec2ff439` |

## 3. Results by Input Class (Empirical Differential Test: 382/382 IDENTICAL, 0 Disagreements)
| Input Class | Count | Agree | Disagree | Observed Outcome (both ELF & `AspisX2`) |
|---|---:|---:|---:|---|
| R3A CPI boundary units (`unit/*.unit.json`) | 12 | 12 | 0 | 8 `ok`, 3 `err`, 1 `panic` |
| R3A full Pool fixtures (`gen,fix,extra,worst,seq`) | 315 | 315 | 0 | 14 `ok` (incl. `seq-000` init, `seq-257` checkpoint), 301 `err` (note: historical R3A `seq-001..256` deposits hit `Custom(1095966745)` `InsufficientDepositFunds` and old 324 B `ASQ8` v1 settlements hit `InvalidInstructionData` identically on both sides) |
| R3A extension (`checkpoint-occupied-0..8` + 18 old v1 withdrawals) | 27 | 27 | 0 | 9 checkpoints `ok`; 18 old 324 B `ASQ8` v1 withdrawals `err InvalidInstructionData` |
| **New v2 real stage-2 settlements** (`withdrawal-{0,37}` 344 B `874db721…`/`f062ea47…`, `transfer-{0,37}` 1,576 B `903d89b9…`/`a2f7ed42…`; exact match to `stage2-carriers.json`) | 4 | 4 | 0 | **4/4 `ok`** (`2/2`–`4/4` CPIs, `13–19` accounts, `1,258,205`–`1,277,935 CU`) |
| **New v2 legacy-v1 carrier rejections** (496 B, version 1, all 4 stage-2 settlements) | 4 | 4 | 0 | **4/4 `err Custom(1095966776)`** (`0x41532038` `InvalidDeliveryCarrier`, `0/0` CPIs) |
| **New v2 carrier boundary & mutation rejections** (`319 B` too short ×2, `2,701 B` too long ×2, `0x00` scheme ×2, missing/other-prog/not-adjacent/after-pool, wrong kind ×2, wrong magic; `320 B` min-len & `2,700 B` max-len digest; ciphertext bit flips ×3) | 18 | 18 | 0 | 13 `err Custom(1095966776)` (`0x41532038`), 5 `err Custom(1095966777)` (`0x41532039` `DeliveryDigestMismatch`), all `0/0` CPIs |
| **New v2 withdrawal authority-hint rejections** (`withdrawal-0` hint xor-1 & hint zero) | 2 | 2 | 0 | 2 `err Custom(1095966742)` (`0x41532016` `InvalidVaultAuthority`, `0/0` CPIs) |
| **Total differential comparisons** | **382** | **382** | **0** | **0 disagreements** (empirical measurement, not a proof) |
| **Planted fault controls** (`byte` return-data bit flip + `error` `Custom(4243)` on `v2-stage2-transfer-0`) | 2 | — | — | **2/2 detected** (`DIFFERENT (6)`, exit 1) |

## 4. Capped Build-Host Receipts (`systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`; free disk `80 GiB` ≥ `66 GiB`)
| Step | Command (summary) | Exit | Wall | Peak RSS (KiB) | Swaps |
|---|---|---:|---|---:|---:|
| `compile` | `f2_compile.sh pkg raw/AspisX2 build` (Lean 4.36.0-rc2, 7 modules) | 0 | 0:25.49 | 2,729,748 | 0 |
| `link` | `f2_link.sh build obj-closure build/f2run 2` (1,776 objects) | 0 | 0:19.45 | 1,154,648 | 0 |
| `v2-replay-build` | `cargo +1.94.1 build --release --offline --locked --features r1p-check --bin f2_v2_replay` | 0 | 0:02.47 | 343,644 | 0 |
| `r3a-replay` | `f2_pool_replay` (315 + 27 specs) + `f2_boundary_unit` (12 units) vs `aspis_pool.so` | 0 | 0:02.72 | 27,024 | 0 |
| `r3a-units` / `r3a-full` / `r3a-ext` | `f2_unit_run.sh` (12) + `f2_run.sh` (315 + 27) + `f2_compare.py` | 0 | 0:02.36 / 3:02.99 / 0:35.46 | 85,636 / 106,800 / 90,404 | 0 |
| `v2-replay-pass` / `v2-run-pass` | `f2_v2_replay` (28 v2 cases) + `f2_run.sh` + `f2_compare.py` | 0 | 0:00.37 / 0:56.73 | 29,068 / 95,704 | 0 |
| `plants` | `byte` + `error` fault injections on `v2-stage2-transfer-0` + `f2_compare.py` | 0 | 0:04.04 | 93,320 | 0 |
