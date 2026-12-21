# Aspis V2-PIN-3 Promotion-Condition Closure (`D1`–`D3`) and Frozen Hash Record

This document records the remediation of Defects `D1`, `D2`, and `D3` from [REFEREE-PIN3.md](REFEREE-PIN3.md) and freezes the resulting `V2-PIN-3` binaries, Charon/Aeneas/Lean `4.36.0-rc2` extractions, and runtime evidence. All edits live inside `docs/v2-128/` as deterministic Python overlays over pinned base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, leaving `v2-pin1.sha256` (`170` files) and `v2-pin2.sha256` (`26` files) untouched. Both SBF v3 ELFs rebuild byte-identically from a clean target directory (`682fb573...` at `1,796,096` bytes for the verifier and `f1eb3289...` at `505,312` bytes for the Pool), and every signed payment transaction settles verification and pool operations in one Solana transaction within `1,300,000` compute units (CU), peaking at **`1,289,359` CU** (**`+10,641` CU** below `1,300,000` CU, **`+10,640` CU** below `1,299,999` CU, measured).

Target not yet established. The project objective remains more than `128` bits of classical attack-work security without grinding within `1,300,000` CU for verification and settlement in one Solana transaction after proof staging. Closing `D1` through `D3` freezes the compiled `V2-PIN-3` implementation and its runtime and extraction gates, while establishing the security contract for the frozen binaries still requires re-proving verifier acceptance refinement (`AspisV2/Funs.lean` `fe9969cc...`), prover refinement (`AspisV2Prover/Funs.lean` `54792cd6...`), and Pool funds-preservation refinement (`AspisV2Pool/Funs.lean` `d9243c1d...`), regenerating the Lean privacy rank certificates for the `211`-active-row schedule, formalising the Faerie Gold salt-uniqueness reduction under `SaltFamilyCR_24` and `NullifierHashCR_24` with domain bounds `lane < 8` and `leaf_index < 2^20`, proving a concrete multi-session campaign bound accounting for shared hash logs and SHA-256 binding, establishing fresh cross-call wallet entropy, migrating the separate browser-wallet branch to `AS2D` v2 while retaining duplicate-nullifier deduplication, and bridging the Solana runtime and SBF compiler boundary.

Throughout this record, quantities are labelled as **measured** (observed directly from SBF compilation, Charon/Aeneas/Lean runs, host elimination, or signed LiteSVM execution inside capped `6 GiB / 8 GiB` zero-swap scopes on `BUILD_HOST`), **estimated** (derived from measured worst-case CU plus analytical allowances), or **proved** (established by direct source inspection or exact finite-field arithmetic).

## 1. Defect Closure Mapping (`D1`–`D3`)

### `D1`: Pool Account-Version and Adapter Binding Isolation, and `StaleDepositLeafIndex`

In the pre-fix `V2-PIN-3` candidate, Pool master, lane, checkpoint, and root-page accounts retained their `V2-PIN-2` version fields and the verifier adapter retained its `V2-PIN-2` `PROFILE_BINDING` and `RELEASE_BINDING`, allowing probe `1f` of [referee_pin3_exploits.rs](referee_pin3_exploits.rs) to settle a spend against a pre-fix `V2-PIN-2` Pool containing duplicate-salt deposits. In addition, `AS2D` v2 reused `StateHistoryMismatch` (`0x4153_2003`) on stale `expected_leaf_index` rather than a distinct error variant.

**Fix ([pin3/faerie_v2_pin3.py](pin3/faerie_v2_pin3.py)).** We added three overlay steps to `faerie_v2_pin3.py` so every pre-fix `V2-PIN-2` Pool account and adapter binding fails closed:

1. In `crates/aspis-statement/src/pool_v1/pair_forest_accounts.rs`, we incremented `POOL_V1_PAIR_FOREST_MASTER_VERSION`, `POOL_V1_PAIR_FOREST_LANE_VERSION`, and `POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION` from `2` to `3`, matching V1 commit `9ef6d2922b8` verbatim so `POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING` carries `[3, 3, 3]` at bytes `12..15` (`20..23` in the serialised master image).
2. In `crates/aspis-statement/src/pool_v1/f5w24_types.rs`, we introduced `LANE_ACCOUNT_24_VERSION = 2` (replacing hardcoded `1` at byte `8` of `PairForestLaneState24`), bumped `MAGIC_CHECKPOINT_24` from `ASPF24C1` to `ASPF24C2` (`CHECKPOINT_ACCOUNT_24_VERSION = 2`), and bumped `ROOT_PAGE_24_VERSION` from `1` to `2`.
3. In `programs/r1-cost-probe/src/r1_pool_adapter_w24.rs`, we replaced both `PROFILE_BINDING` and `RELEASE_BINDING` with fresh deterministic SHA-256 constants scoped to `V2-PIN-3`: `sha256("aspis:v2-pin3:faerie-gold:f5w24:profile-binding:v3") = f4913821941e84949fc4f76d01ea5c15d5855db46e77b0682a1543898c51d869` and `sha256("aspis:v2-pin3:faerie-gold:f5w24:release-binding:v3") = 3a865fe1a4c465e875aad1016b5ad2c78ce5d8d59ab2fefee7c950ea13a1014f` (under `private-leaf-salts`), plus distinct unsalted constants (`4f311661...` and `9268f7c2...`).
4. In `programs/aspis-pool/src/error.rs`, we added `StaleDepositLeafIndex = 0x4153_203A` (matching V1 commit `c47705babd4`), and in `programs/aspis-pool/src/pair_forest_w24.rs` (`load_deposit_inputs_24`), we returned `PoolV1ProgramError::StaleDepositLeafIndex` when `req.expected_leaf_index != lane.tree.next_leaf_index`.

**Tests and measured result.** In [pin3/v2_pin3_negative.rs](pin3/v2_pin3_negative.rs), we updated `as2d_fg_stale_expected_leaf_index_duplicate_salt` and `as2d_fg_future_expected_leaf_index` to require exact error code `0x4153_203A` and added ten signed LiteSVM negative tests confirming rejection with byte-identical protected state: `as2d_fg_pin2_master_version_rejected`, `as2d_fg_pin2_lane_version_rejected`, `as2d_fg_pin2_root_page_version_rejected`, `as2c_fg_pin2_master_version_rejected`, `as2c_fg_pin2_lane_version_rejected`, `asq2_fg_pin2_master_version_rejected`, `asq2_fg_pin2_lane_version_rejected`, `asq2_fg_pin2_checkpoint_magic_rejected`, `asq2_fg_pin2_root_page_version_rejected`, and `asq2_fg_pin2_profile_release_binding_rejected` (which registers an active registry entry for the `V2-PIN-2` bindings and verifies the real `V2-PIN-3` verifier adapter rejects inside CPI). In [referee_pin3_exploits.rs](referee_pin3_exploits.rs), probe `1f` initialises a Pool with the pinned `V2-PIN-2` Pool ELF (`af42551c...`), deposits duplicate-salt notes via `AS2D` v1, checkpoints, swaps to the frozen `V2-PIN-3` Pool ELF (`f1eb3289...`) and Verifier ELF (`682fb573...`), and now confirms that `ASQ2` (`0x4153_2001` `InvalidAccountType` in `4,863` CU), `AS2D` v2, and `AS2C` all fail closed with state unchanged (**measured**). In [pin3/run_mutations_pin3.py](pin3/run_mutations_pin3.py), new single-check mutants `FG08..FG12` are all killed (`5/5`) by their targeted tests (**measured**).

### `D2`: Section 7 `ASQ2` Forged-Trace Salt Coverage and Missing Zero-Lane-9 Wire Tests

In the pre-fix [pin3/v2_pin3_negative.rs](pin3/v2_pin3_negative.rs), Section 7 tested recipient-chosen salt, duplicate output salt, and withdrawal change salt reuse only by submitting an honest proof against a mutated `PaymentPublic24`, and checked zero-lane-9 rejection on transfer `change_commitment` while omitting transfer `recipient_commitment[9] == 0` and withdrawal `change_commitment[9] == 0`.

**Fix ([pin3/v2_pin3_negative.rs](pin3/v2_pin3_negative.rs)).** Because the width-24 AIR rejects both forged output salts (links `133..136`) and `cm[9] == 0` (row `1019` sentinel `z[2]*z[3] - 1 = 0`), no genuinely proved valid proof can satisfy a forged-salt or zero-lane-9 statement. We therefore combined three verification layers directly inside Section 7:

1. We added locally Poseidon2-consistent forged-trace builders (`build_forged_transfer_trace_fg`, `build_forged_withdrawal_trace_fg`) and row-by-row AIR diagnostics (`diagnose_trace_air_fg`) for four vectors: recipient-chosen salt (`7a-1`), duplicate output salt (`7a-2`), forged change salt preserving offset `d` to isolate links `133` and `134` (`7a-2b`), and withdrawal change salt reuse (`7b-1`). Each test asserts `sem_bad == 0 && copy_sum_nz` (confirming every non-copy equation holds across all `1,024` rows and only Faerie Gold copy links fail) and verifies that `prove_f5w24_fixture_with_ranks` rejects the forged trace (`Error::Semantic`), alongside on-chain real-verifier CPI rejection with state unchanged.
2. We added `asq2_fg_recipient_commitment_zero_lane9_rejected` (`7a-5`, transfer) and `asq2_fg_withdrawal_change_commitment_zero_lane9_rejected` (`7b-1b`, withdrawal) using the real zero-lane-9 preimage (`owner = [2, 11, 22, 33, 44, 55, 66, 77, 88, 99]`, `amount = 89,520,956`, `asset_id = 77`, `salt = derive_deposit_salt_24(0, 0)`, `cm[9] == 0`). Each verifies `PaymentPublic24::validate().is_err()`, asserts that a forged trace zeroing row `540[9]` and row `1019[2..4]` fails the AIR (`sem_bad >= 1`) and is refused by the release prover, and submits an on-chain `ASQ2` transaction backed by a genuinely proved honest proof account with raw wire bytes setting the target commitment to `z_cm`, asserting pre-CPI Pool rejection (`!err.contains("invoke [2]")`) and unchanged state.

**Tests and measured result.** `v2_pin3_negative` grew from `151` to `164` checks and passed **`164 / 164`** (`147` negative, `17` positive, `34.77` s wall, `77,144` KiB RSS, `0` swaps). In [pin3/run_mutations_pin3.py](pin3/run_mutations_pin3.py), new mutants `FG13_d2_transfer_recipient_zero_lane9` and `FG14_d2_withdrawal_change_zero_lane9` are both killed (`2/2`) by their exact pre-CPI assertions (**measured**).

### `D3`: Misaddressed Absorb-Row Cells in `pin3/patch_harnesses_pin3.py`

In step `6d` of `f5h_diff`, four perturbations previously targeted zero-padded absorb-row lanes (`(444, 18)`, `(460, 14)`, `(492, 14)`, `(508, 18)`) rather than the active Faerie Gold salt lanes.

**Fix ([pin3/patch_harnesses_pin3.py](pin3/patch_harnesses_pin3.py)).** We replaced the step `6d` perturbation list with the six exact active Faerie Gold salt cells from `f5w24_copy.rs` links `133..136` (`(427, 14)`, `(427, 18)`, `(492, 10)`, `(508, 0)`, `(444, 10)`, `(460, 0)`) together with the four row-`1019` sentinel cells (`(1019, 0..4)`). We also updated `patch_harnesses_pin3.py` so scratch copies of `f5w24_matrix.rs`, `v2_record_negative.rs`, and `v2_worst_cu.rs` receive the `V2-PIN-3` `PROFILE` and `RELEASE` bindings without altering any frozen `V2-PIN-1` or `V2-PIN-2` file.

**Tests and measured result.** `f5h_diff` passed all differential, quad-AIR, dual-copy, and Faerie Gold perturbation checks in `0.13` s (`2,464` KiB RSS, `0` swaps, **measured**).

## 2. Full Gate Re-Execution and Single-Transaction CU Headroom

All builds, extractions, and LiteSVM suites ran in a fresh sibling workspace on `BUILD_HOST` from pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` (`-j 3`, release builds, zero swap, LiteSVM only, signature verification enabled).

| Gate / target | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Measured result |
|---|---:|---:|---:|---:|---|
| `aspis_pool.so` SBF v3 build (and clean rebuild) | `0` | `28.40` (`45.56`) | `639,568` (`641,220`) | `0` | `505,312` B, `f1eb3289...`, `0` diags in `pair_forest_w24.rs`, byte-identical clean rebuild |
| `aspis_r1_cost_probe_program.so` SBF v3 build (and clean rebuild) | `0` | `36.31` (`29.37`) | `636,736` (`636,136`) | `0` | `1,796,096` B, `682fb573...`, `0` new stack diags, byte-identical clean rebuild |
| `f5h_diff` | `0` | `0.13` | `2,464` | `0` | All differential, AIR, and corrected `6d` salt/sentinel perturbations passed |
| `v2_record_fixture` (`withdrawal` / `transfer`) | `0` | `5.50` / `5.48` | `42,584` / `42,756` | `0` | `5406a314...` / `aae7ac78...` (`65,372` B), `672/672` mutations each |
| `v2_pin3_negative` | `0` | `34.77` | `77,144` | `0` | **`164 / 164`** passed (`147` neg, `17` pos; `ASQ2` `1,261,805` CU) |
| `v2_pin3_lifecycle_matrix` (empty cache) | `0` | `38.73` | `71,140` | `0` | `8/8` passed; `AS2I` `105,587`, `AS2D` `755,300`, `AS2C` `269,981`, `ASQ2` **`1,277,726`** (`+22,274` below `1.3M`) |
| `v2_record_negative` | `0` | `19.75` | `51,004` | `0` | **`61 / 61`** passed (`55` neg, `6` pos; peak `1,281,606` CU) |
| `f5w24_matrix` (`8/8`) | `0` | `37.50` | `66,028` | `0` | `8/8` passed; peak `SPL-withdrawal-fee37` `1,275,588` CU (`+24,412` below `1.3M`) |
| `v2_pin3_probes worst` (`10/10`) | `0` | `0.13` | `31,236` | `0` | `AS2I` `135,031`, `AS2D` `762,843` (`0` B & `512` B), `AS2C` `272,224` |
| `v2_worst_cu` (`11/11`, `1.5M` trials/case) | `0` | `63.78` | `66,820` | `0` | `11/11` strict pass; peak `pool_rol127_wc_max_odd_prefunded` **`1,289,359` CU** (**`+10,641`** below `1,300,000`, `+10,640` below `1,299,999`) |
| `referee_pin3_exploits` (`1a`–`1f`) | `0` | `32.79` | `92,320` | `0` | All `1a`–`1e` closed; **`1f` fails closed** (`0x4153_2001`, `4,863` CU, state unchanged) |
| `run_mutations_pin3.py` (`51` mutants) | `0` | `416.63` | `442,584` | `0` | **`51 / 51` killed** (`M01..M19` `19/19`, `R01..R15` `15/15`, `L01..L03` `3/3`, `FG01..FG14` `14/14`) |
| `zk128_pin3.py --minors` | `0` | `0.39` | `123,648` | `0` | Ranks `119` / `209` / `319`, `8,246` free base draws, `130.999813` bits at `Q <= 2^96` |
| `emit_v2_pin3.sh verifier` (`AspisV2`) | `0` | `48.18` / `364.21` / `57.12` | `747,840` / `4,780,912` / `4,252,268` | `0` | `1,562` decls, `0` errors, `0` `sorry`/`axiom`/`opaque`, `6` unchanged boundaries |
| `emit_v2_pin3.sh prover` (`AspisV2Prover`) | `0` | `53.61` / `394.83` / `45.69` | `782,000` / `3,918,416` / `3,539,836` | `0` | `1,017` decls, `0` errors, `0` `sorry`/`axiom`/`opaque`, `3` unchanged boundaries |
| `emit_v2_pin3.sh pool` (`AspisV2Pool`) | `0` | `73.75` / `243.27` / `22.87` | `782,924` / `4,079,544` / `2,463,044` | `0` | `1,263` decls, `0` errors, `0` `sorry`/`axiom`/`opaque`, `9` unchanged boundaries |

Every measured payment CU value is identical to the pre-D1 candidate (`0` CU delta from D1): peak single-transaction verification plus settlement is **`1,289,359` CU** (**`+10,641` CU** headroom below `1,300,000` CU, **`+10,640` CU** below `1,299,999` CU). Adding the conservative analytical allowances from [V2-PIN.md](V2-PIN.md) (`<= 4,361` CU unreachable odd siblings, `<= 400` CU Shell-sort movement, `<= 1,300` CU extra SHA-256 scan blocks) retains the **estimated** analytical ceiling of `1,295,420` CU (`+4,579` CU headroom below `1,299,999` CU).

## 3. Exact Hash Replacement Ledger (Pre-D1 Candidate -> Frozen `V2-PIN-3`)

Every superseded hash from commit `1f4f23eb1cd` is mapped below to its replacement in frozen `V2-PIN-3`. All six external template `.lean` files (`AspisV2/{Funs,Types}External_Template.lean`, `AspisV2Prover/{Funs,Types}External_Template.lean`, `AspisV2Pool/{Funs,Types}External_Template.lean`), all three boundary inventories, both native fixture proof hashes (`5406a314...` and `aae7ac78...`), all three masking minor SHA-256 digests, `bad_ret_verifier.so` (`af1e82f5...`), and all toolchain pins remained byte-identical.

| Artefact | Old SHA-256 (pre-D1 candidate `1f4f23eb1cd`) | New SHA-256 (frozen `V2-PIN-3`) |
|---|---|---|
| `aspis_r1_cost_probe_program.so` (Verifier ELF) | `98a4206a6bca4e872146d706db004f90ac6f00d72580e626d748b5853985957e` (`1,796,032` B) | `682fb573675f2e22543a1ed333bafe3a542348f226f1bd1806d8cd2155a66239` (`1,796,096` B) |
| `aspis_pool.so` (Pool ELF) | `8b3c6b634e0adb4527eb7f2cedb37453d8497be19666be41b38224d912f6183e` (`505,272` B) | `f1eb3289fa208abe5e587cad3df4109bcd1fa1959c87d2cf4f0dce578fa5db4f` (`505,312` B) |
| `AspisV2Pin3` / `AspisV2PoolPin3` source tree (`850` files) | `c600ddc2b64efb11f3e8ba186d3183bb96cadcc0a4f84bbb88fb4c15b0879552` | `eabd45cf39bd8ebb80564aac281705b7c6354691e217d11ee1f83ac89d8b09c6` |
| `AspisV2ProverPin3` source tree (`856` files) | `2d2b4846bf77a32bb34869ef2a2b4a750515b6dfd801e26d489af2aad56edf25` | `1810982d962a820124339097e052fb70dc509b10c25f5b102522fea3032dd728` |
| `pin3-verifier` normalised LLBC (`AspisV2`, `1,561 -> 1,562` decls) | `909b02595da7e40226bb1582b23d646cfe56be36922dcc83285f6b6e9a38f3b5` | `7d27c42f64fd727c09203766b710a5272c9504f0205f22dfe5a25994e7fc51fe` |
| `pin3-prover` normalised LLBC (`AspisV2Prover`, `1,017` decls) | `9a2636a8daaa8aa911500025eb68bfb3d81e445b4e64f1ef2ce77403e8ecc8e2` | `0f85073b45d31239cc58b4d04ab70616903c59f5ebcac4e9a05d13a8b3d5e9e0` |
| `pin3-pool` normalised LLBC (`AspisV2Pool`, `1,262 -> 1,263` decls) | `4b185c040480d61b1397e45b51bf943639e85320fba993f0221ef635a37de282` | `39784f6faa8cc32d03c2c5ac1f59f973bdac27963088522d1c5b9a12543b41b4` |
| `verifier/raw/AspisV2/Funs.lean` | `f5be173971c96848e9f2d11314dbc26a1559a751b54bd7cfdcdcbf3fb197b4a8` | `fe9969ccac470594c2c87d6e39ec4274f43cfd735b568d420e08c2841780ae6c` |
| `verifier/raw/AspisV2/Types.lean` | `d9051c9938cf299672264226297713527fc8016bf7bdab1e8f11da28553bafca` | `644ae3cea5854460d16f257efa46707d8a07d43f576ae2b720790113762a8cae` |
| `prover/raw/AspisV2Prover/Funs.lean` | `4860dffc664600add3bdf0c13f6fc55daa72759733085a2f23daad2226263e85` | `54792cd604c2bf59077f3d64a9c445be07f1c8cb8d715a27163623a638894a83` |
| `prover/raw/AspisV2Prover/Types.lean` | `a603a89a08a9d8c371499afffe7763794d71cb270f29bbddb60e89d979c86db7` | `fa1fb4c01a8d26d3ca79d0cbda35a7b08f8d8666c5b6f9f2832f22cdd169e215` |
| `pool/raw/AspisV2Pool/Funs.lean` | `e8d69bd3acb4da5f4f7790cde7e2d8da378224ddaa5a6d5e5c76c2c953867caa` | `d9243c1dbb4f67a72006484001a8dbcadd8703699c7f9f5c365ab216f0993df7` |
| `pool/raw/AspisV2Pool/Types.lean` | `9efb4f949da12e6faea3245ba82efedd2fa1bc02effdbd73427797d0930fbf96` | `a62b7fca6646c26071567ba1cc005f2f18b94a0bd6d6bdbb2e74d3a5130098f3` |

### Where this comes from

All reconstructions, SBF v3 builds, strict Charon/Aeneas/Lean `4.36.0-rc2` extractions, signed LiteSVM suites, adversarial exploit probes, and single-check Pool mutations ran on `BUILD_USER@BUILD_HOST` in a fresh sibling workspace from base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` under `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, `-j 3`, release optimisation, LiteSVM only, and zero deployments or network transactions. Verify the worktree and build-host artefacts via [pin_check3.sh](pin_check3.sh).
