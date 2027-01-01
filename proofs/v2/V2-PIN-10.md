# Aspis V2-PIN-10

V2-PIN-10 consolidates the Aspis V2 Pool and Circle STARK verifier onto the published `solmath-fields` 0.1.0 crate over the Mersenne prime field $M_{31}$ ($p = 2^{31} - 1$), adds per-deposit and cumulative deposit caps with a pause switch (`AS2L`) to the Pool, and replaces the verifier's shift-and-mask `fold_m31` reductions with single-instruction sBPF v3 remainder reduction (`mod64`). The Pool continues to verify and settle each staged 65,372-byte split-key proof and 848-byte afterstate inside a single Solana transaction without grinding, while the Registry (`0ff3ed91`), Upload (`cd59a36c`), Prover (`1e91640d`), and Client (`86239948`) artefacts remain byte-identical to [V2-PIN-9](V2-PIN-9.md).

On the combined Profile N binaries built from crates.io `solmath-fields = "=0.1.0"`, the measured 28-case adversarial LiteSVM peak drops to 1,059,361 CU (240,639 CU below 1,300,000), the computed unconditional analytical static ceiling drops to 1,089,383 CU under the poset sort bound and 1,090,247 CU under the naive sort bound, and all 249 signed negative and lifecycle tests plus all 41 CPI-gate tests pass. The complete 3,277-module Lean 4 dependency closure and five standalone `#print axioms` audit modules compiled cleanly from empty object directories with zero failures, zero swaps, peak single-module RSS of 7,188,800 KiB, and zero axioms outside the 86-name baseline.

## Scope of change from V2-PIN-9

V2-PIN-10 stacks four reproducible Python overlays in order onto the pinned V2-PIN-9 source tree (base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` plus the R12 through PIN-9 overlay chain):

1. **`poolswap` (`docs/v2-128/poolswap/`):** replaces the Pool program's internal width-24 $M_{31}$ Poseidon2 permutation with `solmath_fields::poseidon2::m31_24`, reducing isolated permutation cost from 11,743 CU to 8,575 CU and lowering Pool deposits (`AS2D`) by more than 504,000 CU and checkpoints (`AS2C`) by more than 149,000 CU.
2. **`poolcap` (`docs/v2-128/poolcap/`):** adds the `AS2L` deposit-limits instruction, which writes a 64-byte `ASDL` record into the per-master PDA `["aspis-deposit-limits", master]` when authorised by the Pool's `BPFLoaderUpgradeable` upgrade authority. `AS2L` is the sole Pool instruction exempted from the transaction-level stack-height gate so a multisig program can invoke it by CPI, while `AS2I`, `AS2D`, `AS2C`, and `ASQ2` retain the exact PIN-9 transaction-level stack-height check. Every `AS2D` deposit receives the limits PDA as its trailing account and rejects deposits that violate the active pause flag (`0x41532040`), per-deposit cap (`0x41532041`), or cumulative vault cap (`0x41532042`). An unset System-owned limits PDA permits deposits without cap, so an upgraded pool operates immediately without requiring a limits account to be created first.
3. **`foldpin` (`docs/v2-128/foldpin/`):** applies the FOLDPIN A+B+C verifier arithmetic overlay (`sbpf-mod64-fold`), replacing shift-and-mask `fold_m31` with `% P_U64` on sBPF v3 and grouping 21-query lane accumulations in `lane_vals_f`.
4. **`vercrate_full` (`docs/v2-128/vercrate/`):** maps all 115 verifier `M31`, `Quintic`, `Decic`, `Prepared`, `DenseDot`, `ScalarDot`, `DenseDotG`, `DenseDotGF`, and `m31_batch_inverse` items onto `solmath-fields` 0.1.0 under feature `sbpf-vercrate`, eliminating duplicate field implementations between the Pool and the verifier.

Because `sbpf-mod64-fold` and `sbpf-vercrate` are enabled exclusively by `programs/r1-cost-probe`, the verifier overlays do not alter `aspis-pool`, `aspis-registry`, `aspis-upload`, `aspis-prover`, or `aspis-client`. The split-key circuit, transcript domain tag `v2-f5h-a2t-gaff-b21-q21-nk1`, payment address version byte `0x04`, viewing key prefixes `aspisfvk2:` and `aspisivk2:`, deployment domain `SHA-256("aspis:v2-pin8:nksplit:deployment-domain:v8")`, and `v9` profile and release bindings remain unchanged from V2-PIN-9, which permits in-place upgrades of the live devnet and Edgenet Pool and Verifier programs without redeploying Registry or Upload or migrating existing pool accounts.

## Artefact table

All binaries were built in release mode under Profile N (`crate-type = ["cdylib"]`, `lto = "fat"`, `codegen-units = 1`, sBPF v3, platform-tools v1.57) inside individual memory-capped cgroups (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`) on `BUILD_HOST`. The published `solmath-fields` 0.1.0 archive on crates.io (`solmath-fields-0.1.0.crate`, SolMath tag `solmath-fields-v0.1.0`, commit `a32d0b97f0b`) measures 64,386 bytes and has SHA-256 `82e8b2e649f44a09b300e1d8be231cfe089b2b5edb6491635fe6ef9941e4f354`. Both the Pool and verifier `Cargo.lock` files pin that exact checksum in registry mode, and the in-repository vendored copy in `crates/solmath-fields` (90 files, tree SHA-256 `5f8c09c49c0c3167e4a7260cab6d06dee4cf056d4657344b6b32f8bc377251cc`) matches `a32d0b97f0b`.

### On-chain ELFs and test-harness binaries

| Target | Artefact | Bytes | Frame diags | SHA-256 | Basis |
| --- | --- | ---: | ---: | --- | --- |
| Pool (Profile N, vendored) | `aspis_pool.so` | 339,864 | 0 | `d438bf3c9e0187f80fddf850d73fac28d0fc098429d96ba11baf74694607bfa5` | Measured |
| Pool (Profile N, crates.io registry) | `aspis_pool.so` | 339,864 | 0 | `d438bf3c9e0187f80fddf850d73fac28d0fc098429d96ba11baf74694607bfa5` | Measured |
| Verifier (Profile N, crates.io registry, v1 and v2) | `aspis_r1_cost_probe_program.so` | 732,504 | 0 | `cab013196e4ffb28c8cfe24eba69f727ecb08f71150ac677c436bcff9fea289d` | Measured |
| Registry (Profile N, unchanged) | `aspis_registry.so` | 179,312 | 0 | `0ff3ed91a16fe3b3a30e5a3a6eec09dba9f4d10827c04fc4ec0966d97d01c328` | Measured |
| Upload (Profile N, unchanged) | `aspis_upload.so` | 19,512 | 0 | `cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f` | Measured |
| CPI caller (test harness) | `aspis_cpi_caller.so` | 23,752 | 0 | `9a5e33f3e9c4dc1885bc4ca1a3dd8ab7dd02a18e6bdfbc89c94c496566075765` | Measured |

The Pool build recipe (`docs/v2-128/pin10rc/build_pool_dual.sh`) produces byte-identical `aspis_pool.so` (`d438bf3c`) in both `SOLMATH_FIELDS_SOURCE=vendored` and `SOLMATH_FIELDS_SOURCE=registry` modes and across clean rebuilds, verified against crates.io by [verify_published_crate.sh](pin10rc/verify_published_crate.sh). The verifier build recipe (`docs/v2-128/vercrate/build_verifier_dual.sh`) produces byte-identical `aspis_r1_cost_probe_program.so` (`cab01319`, 86,590 `.text` sBPF instructions, 124,720 bytes smaller than V2-PIN-9) across clean registry rebuilds, verified against crates.io by [verify_published_crate_verifier.sh](vercrate/verify_published_crate_verifier.sh). Comparing registry mode (`cab01319`) against vendored mode (`e1c2c5a6fcfca66ca7eb13980d884a6393dc671c9c949f5a0945b7b26de0a1db`) confirms byte-identical `.text` opcodes and zero `solmath-fields` panic locations, with only a 27-byte `.rodata` ordering permutation between two Aspis panic `Location` records caused by `aspis-core`'s crate metadata hash changing between path and registry dependencies.

### Charon and Aeneas translation hashes

Every translation below was emitted with strict Charon 0.1.315 (`--include solmath_fields` for Pool and Verifier) and Aeneas `0d21a9ec` inside capped scopes on `BUILD_HOST`, using last-match-wins `--remap-path-prefix` normalisation so registry-mode Pool translations match vendored mode byte for byte across all four files. All `51` `solmath_fields` definitions in `AspisV2Pool/Funs.lean` and all `94` `solmath_fields` definitions in `AspisV2/Funs.lean` match `SolmathFields/Funs.lean` identically. Every external template file (`TypesExternal_Template.lean` and `FunsExternal_Template.lean`) remains byte-identical to V2-PIN-9.

| Crate / namespace | File | Bytes | SHA-256 | Notes |
| --- | --- | ---: | --- | --- |
| `SolmathFields` (0.1.0) | `SolmathFields/Types.lean` | 3,191 | `d5abb45ee01cab6423f8dcf787f49e27bae00e6f44f7ee99f7cc2c7078505490` | Emitted from published 0.1.0 (`a32d0b97f0b`) |
| `SolmathFields` (0.1.0) | `SolmathFields/Funs.lean` | 630,666 | `ee236ff4b1458355fbd677b5298f6c95f88af08ada7dc20b11f14153a1c5c77f` | Emitted from published 0.1.0 (`a32d0b97f0b`) |
| `SolmathFields` (0.1.0) | `SolmathFields/FunsExternal.lean` | 2,274 | `df057687415ebcab088479eb4fb4e51ae348ffb6d4e8f5ac268910e811604889` | Hand-written external helper in crate |
| `SolmathFields` (0.1.0) | `SolmathFields/FunsExternal_Template.lean` | 1,991 | `7215998d120153b805768334b343ed06cef7c847314ad7c5ced8eaadda61990e` | Aeneas template |
| `AspisV2Pool` (registry and vendored) | `AspisV2Pool/Types.lean` | 66,389 | `6c308b5a32868a26ef338a6d21c9a136c71c6c129afdaac24ee54ce74b8080f7` | Byte-identical across registry and vendored |
| `AspisV2Pool` (registry and vendored) | `AspisV2Pool/Funs.lean` | 1,332,435 | `194af0ea529a96648e8725827a401eba254005a23503309d60276e7b5113ca40` | Byte-identical across registry and vendored |
| `AspisV2Pool` (registry and vendored) | `AspisV2Pool/TypesExternal_Template.lean` | 2,837 | `9afe62cd7b5bc622ca929ca1cedf9d6a78362b57760fcf9093e51560559b015c` | Unchanged from V2-PIN-9 |
| `AspisV2Pool` (registry and vendored) | `AspisV2Pool/FunsExternal_Template.lean` | 27,197 | `04600884395d7a2f1b3390c229e8ea5de8d99c128334a9aee6c855267880bbdf` | Unchanged from V2-PIN-9 |
| `AspisV2` verifier (registry) | `AspisV2/Types.lean` | 158,271 | `711667cb627d6870594c5be2433a93486848dcd3ecd749afd087fb7fb5eccf6c` | FOLDPIN + VERCRATE-FULL |
| `AspisV2` verifier (registry) | `AspisV2/Funs.lean` | 3,008,372 | `5d3503d1319e32e23016243a7f483f15e25357e64f252a8c93b5b8412b9e1713` | FOLDPIN + VERCRATE-FULL |
| `AspisV2` verifier (registry) | `AspisV2/TypesExternal_Template.lean` | 2,859 | `0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910` | Unchanged from V2-PIN-9 |
| `AspisV2` verifier (registry) | `AspisV2/FunsExternal_Template.lean` | 20,477 | `f0d175df3edfd65666b5636e5edb9c6b21f263ce8513a7b2a6f1a066a7fdcba5` | Unchanged from V2-PIN-9 |
| `AspisV2Pin8` (staged from `AspisV2`) | `AspisV2Pin8/Types.lean` | 5,139 | `6d5bef310d6e945bcaea89b2a903d2b66a368e65c48f3a015cab7b23e58232f5` | Staged via `stage_vercrate_lean.py` |
| `AspisV2Pin8` (staged from `AspisV2`) | `AspisV2Pin8/Funs.lean` | 3,008,397 | `ecf1e517c11c257520284a752c432efd132417e9df55712542e3843906809950` | Staged via `stage_vercrate_lean.py` |
| `AspisV2Prover` (unchanged) | `AspisV2Prover/Types.lean` | 54,946 | `bb42c54b93f5454ecd83b2c181ddfff40142b747e2d92e34c792cd4815b6017f` | Unchanged from V2-PIN-9 |
| `AspisV2Prover` (unchanged) | `AspisV2Prover/Funs.lean` | 1,918,092 | `1e91640d42f73d15ffe054d1a80339f4dee16cb151444a01837725c6c4de911c` | Unchanged from V2-PIN-9 |
| `AspisV2Client` (unchanged) | `AspisV2Client/Types.lean` | 69,336 | `e5f8709f3a64d90948dafcdab01b7c87babd24951728b1096cdc34367c07ec7f` | Unchanged from V2-PIN-9 |
| `AspisV2Client` (unchanged) | `AspisV2Client/Funs.lean` | 2,303,536 | `86239948ea7590d5cf89b66eba6a802f3f4af3fc299448a48483eb5b36c74a98` | Unchanged from V2-PIN-9 |

## Compute-unit measurements and static ceilings

All runtime figures below were **measured** in LiteSVM against the final Profile N Pool (`d438bf3c`) and registry VERCRATE-FULL verifier (`cab01319`) using identical signed proofs across the bump-241 and bump-254 fresh and upgrade lifecycle matrices, the 10-case worst-CU lifecycle probes, the 11-case worst-CU settlement suite, the 249-test negative suite, the 41-test CPI gate, the upgrade-without-limits rehearsal, and the 28-case register-traced `cuceil` suite. Every verification and settlement executes inside a single Solana transaction under the 1,300,000 CU budget.

### Measured LiteSVM operations against V2-PIN-9

| Operation | Kind | V2-PIN-9 CU | V2-PIN-10 CU | Delta vs V2-PIN-9 |
| --- | --- | ---: | ---: | ---: |
| `AS2I` native SOL (lifecycle / worst probe) | Measured | 93,092 / 122,537 | 90,923 / 118,428 | -2,169 / -4,109 |
| `AS2I` SPL (lifecycle / worst probe) | Measured | 129,555 / 131,999 | 127,179 / 127,681 | -2,376 / -4,318 |
| `AS2D` native SOL deposit (lifecycle peak / worst probe) | Measured | 750,392 / 749,429 | 244,079 / 242,694 | -506,313 / -506,735 |
| `AS2D` SPL deposit (lifecycle peak / worst probe) | Measured | 758,282 / 761,302 | 251,447 / 257,102 | -506,835 / -504,200 |
| `AS2C` checkpoint (lifecycle peak / worst probe) | Measured | 266,944 / 272,237 | 117,746 / 122,863 | -149,198 / -149,374 |
| `ASQ2` native SOL transfer (fee 0 / fee 37) | Measured | 1,157,314 / 1,165,245 | 1,023,592 / 1,031,393 | -133,722 / -133,852 |
| `ASQ2` SPL transfer (fee 0 / fee 37) | Measured | 1,156,868 / 1,175,787 | 1,023,197 / 1,041,559 | -133,671 / -134,228 |
| `ASQ2` native SOL withdrawal (fee 0 / fee 37) | Measured | 1,159,896 / 1,157,588 | 1,026,145 / 1,023,670 | -133,751 / -133,918 |
| `ASQ2` SPL withdrawal (fee 0 / fee 37) | Measured | 1,169,061 / 1,182,497 | 1,034,837 / 1,048,016 | -134,224 / -134,481 |
| `ASQ2` 11-case worst-CU peak (`pool_rol127_wc_max_odd_prefunded`) | Measured | 1,192,845 | 1,058,033 | -134,812 |
| `AS2L` top-level create (fresh / prefunded) | Measured | — | 10,968 / 13,717 | — |
| `AS2L` top-level update | Measured | — | 8,324 | — |
| `AS2L` CPI multisig PDA (create / update / clear) | Measured | — | 16,820 / 14,176 / 14,174 | — |
| `AS2L` CPI forwarded signer (create / update) | Measured | — | 15,207 / 12,563 | — |
| `AS2D` refused over single cap (`0x41532041`, SOL / SPL, state unchanged) | Measured | — | 228,232 / 235,292 | — |
| `AS2D` refused over total cap (`0x41532042`, SOL / SPL, state unchanged) | Measured | — | 229,834 / 236,479 | — |
| `AS2D` refused while paused (`0x41532040`, SOL / SPL, state unchanged) | Measured | — | 228,230 / 236,475 | — |

### 28-case `cuceil` and analytical static ceiling

We executed all 28 register-traced adversarial `cuceil` cases on the final combined binaries (`d438bf3c` + `cab01319`) and reconciled every case to zero instruction and zero CU error against the LiteSVM meter ([summary.json](pin10rc/receipts/summary.json), [counts.tsv](pin10rc/receipts/counts.tsv), [cuceil_final.json](pin10rc/receipts/cuceil_final.json)). All 28 cases passed strict verification (`all_strict_pass = true`), with `rare_p_twofold_sites = 0` and 24 remaining conditional-subtract sites (`active_p_extra = 333` CU).

| Quantity | Kind | V2-PIN-9 CU | V2-PIN-10 CU | Margin below 1,300,000 |
| --- | --- | ---: | ---: | ---: |
| 28-case adversarial peak (`adv_241_wc_max_c2700_pref1_rol_d18_coll`) | Measured | 1,194,118 | 1,059,361 (verifier 991,948 + pool/CPI 67,413) | 240,639 |
| Analytical ceiling (no rare events, poset sort) | Computed | 1,206,118 | 1,069,811 | 230,189 |
| Analytical ceiling (8 query blocks / 43 duplicates, poset sort) | Computed | 1,213,406 | 1,077,099 | 222,901 |
| Analytical unconditional ceiling (45 OOD retries, poset sort) | Computed | 1,225,810 | 1,089,383 | 210,617 |
| Analytical unconditional ceiling (45 OOD retries, naive sort) | Computed | 1,226,674 | 1,090,247 | 209,753 |

All final runtime suites on the combined binaries exited 0 with zero swaps ([gates-runs.tsv](pin10rc/receipts/gates-runs.tsv)): CPI gate 41/41 (13 positive, 28 negative, [cpi_gate.json](pin10rc/receipts/cpi_gate.json)), combined negative suite 249/249 (37 positive, 212 negative covering all 199 PIN-9 checks plus 50 POOLCAP checks, all rejections leaving protected state unchanged), worst-CU lifecycle probes 10/10 ([probes_final.json](pin10rc/receipts/probes_final.json)), 11-case worst-CU settlement suite 11/11 ([worst_cu_final.json](pin10rc/receipts/worst_cu_final.json)), fresh and upgrade lifecycle matrices at bumps 241 and 254 ([matrix_fresh_241.json](pin10rc/receipts/matrix_fresh_241.json), [matrix_upgrade_241.json](pin10rc/receipts/matrix_upgrade_241.json), [matrix_fresh_254.json](pin10rc/receipts/matrix_fresh_254.json), [matrix_upgrade_254.json](pin10rc/receipts/matrix_upgrade_254.json)), and the in-place upgrade rehearsal without creating a limits PDA ([upgrade_nolimits.json](pin10rc/receipts/upgrade_nolimits.json)).

## Clean-room Lean replay

We executed a clean-room replay of the complete 3,277-module V2-PIN-10 dependency closure ([SELECTION-PIN10.tsv](pin10rc/SELECTION-PIN10.tsv)) and five standalone `#print axioms` audit modules on `BUILD_HOST` from completely empty object directories with zero reuse of per-lane or historical object caches, using Lean 4.36.0-rc2, Aeneas `0d21a9ec`, and the pinned `BCHLink` library. Every module ran `lake env lean -j1 -M7000 -DElab.async=false` under `timeout 900` inside its own `systemd-run --user --scope` cgroup capped at `MemoryHigh=7G`, `MemoryMax=8G`, and `MemorySwapMax=0`.

The selection extends the 2,829 V2-PIN-7 modules with `Cost3.{Security,Proved}`, the 148 `b3model` and `Rank5` dependencies, the 16 `SolmathFields` crate, `poolswap`, and `pin10pool.As2lFrame` modules, the 10 staged V2-PIN-10/PIN-9 translation and `AspisTree16` modules, the 24 `nkmodel` modules, the 190 `nkwallet` modules (`14` in `mask`, `33` in `arith`, `143` in `join`), the 25 `nkrefine` modules (combining the 18 VERCRATE-FULL ports, the `PoolCodeNK` port, and the unchanged PIN-9 modules), and the 33 `complete9` modules (including the 6 ported reverse-completeness and Pool settlement modules).

### Replay execution, concurrency, and resumes

Modules 1 through 2,591 compiled sequentially (`--jobs 1`), and modules 2,592 through 3,277 compiled up to four modules at a time (`--jobs 4`, each module still Lean `-j1` in its own 8 GiB cgroup scope, starting a module only after all of its imports completed). Four stops and resumes occurred during the replay, each after isolating the failing module, porting its proof script through `replay_pin10.py` without altering any headline theorem statement, verifying the fix with a focused single-file compile, and resuming from the persistent workspace:

1. **Stop at 382/3,277 (`run/main_cone10:compose4.Dispatch`, `--jobs 1`):** `processor.process_instruction` now checks `is_set_deposit_limits_gate_v1` before the stack-height gate. In commit `fa0320b2bed`, we added proof ports in `replay_pin10.py` for five downstream AS2L callers (`compose4.Dispatch`, `compose.AuditProbe`, `compose.NonVacuity`, `funds11.NonVacuity`, and `ArithPoolOuter`) and resumed.
2. **Stop at 2,524/3,277 (`run/main_cone10:compose.AuditProbe`, `--jobs 1`):** induction binder counts on `HistoryW24.root` and `PhysicalHistoryW24.poolRoot` in `compose.AuditProbe` and `funds11.NonVacuity` exceeded the expected arity by one. In commit `789b151a14e`, we corrected both binder counts in `replay_pin10.py` and resumed.
3. **Planned pause at 2,591/3,277 (switch to `--jobs 4`):** the sequential driver was paused to add `--jobs N` topological scheduling to `replay_pin10.py` (commit `4b4f4073c6f`) and resumed from module 2,592 onward at `--jobs 4`.
4. **Stop at 2,643/3,277 (`run/main_cone10:compose.NonVacuity`, `--jobs 4`):** in `no_receipt_of_stack_diverges`, the existential witness `_` passed to `stack_required` left an unsolved metavariable. In commit `de689eac885`, we supplied the explicit witness `.spend (withdrawal r.keys)` in `_port_compose_nonvacuity` (leaving all 14 `theorem`/`lemma` statements in `compose/NonVacuity.lean` byte-identical), compiled `compose.NonVacuity` focused (`exit 0`, 21.20 s, 5,095,712 KiB RSS, 0 swap), and resumed at `--jobs 4`.
5. **Stop at 2,832/3,277 (`run/proof:WriteSentinel`, `--jobs 4`):** `power` referenced the removed `AspisV2Pool.aspis_core.field.M31.mul` and `Perm.m31_mul_spec` to reason about `AspisV2Client`'s `m31_inv_24_loop`. In commit `1663b9bd2f8`, we added `_port_write_sentinel` in `replay_pin10.py` calling `Perm.m31_mul_client_spec` directly on `AspisV2Client.aspis_core.field.M31.mul` (leaving all 5 `theorem`/`lemma` statements in `WriteSentinel.lean` byte-identical), compiled `WriteSentinel` focused (`exit 0`, 2.26 s, 4,869,800 KiB RSS, 0 swap), and resumed at `--jobs 4` to completion (`REPLAY10_COMPLETE: 3277/3277 passed in 1058.75s` for the final 444-module leg).

### Measured replay totals

Final receipts were collected at source revision `1663b9bd2f84ee8b6103b521e5aed6b14026e2c0` in [runs-pin10.tsv](pin10rc/receipts/runs-pin10.tsv) and summarised in [SUMMARY-pin10.txt](pin10rc/receipts/SUMMARY-pin10.txt). Peak single-module RSS across all 3,282 compilations was 7,188,800 KiB (6.86 GiB) on `run/main_cone10:CommitC1C2Refine`. The five longest-running modules were `compose6.PWrite` (530.48 s), `nkwallet.join.RenderMeasureNK` (323.12 s), `iff.Pin5AlgebraData` (243.42 s), `nkwallet.mask.B12P14MeasureNK` (229.10 s), and `Priv.P14.Measure` (203.17 s).

| Group | Modules | Exit 0 | Failed | Summed wall (s) | Peak RSS (KiB) | Swaps |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `pin5_base` (including `Cost3.Security`, `Cost3.Proved`) | 1,211 | 1,211 | 0 | 5,634.08 | 6,336,072 | 0 |
| PIN-7 / PIN-10 joint cone (`run/*`) | 1,579 | 1,579 | 0 | 11,135.11 | 7,188,800 | 0 |
| PIN-7 `closeout`, `closeout7`, `jointwit`, `Vault7` | 41 | 41 | 0 | 182.66 | 5,503,920 | 0 |
| `b3model` and `Rank5` | 148 | 148 | 0 | 846.80 | 5,800,052 | 0 |
| `SolmathFields` crate, `poolswap`, and `pin10pool.As2lFrame` | 16 | 16 | 0 | 208.80 | 5,465,944 | 0 |
| Staged PIN-10 / PIN-9 translations and `AspisTree16` | 10 | 10 | 0 | 169.69 | 4,325,400 | 0 |
| `nkmodel` | 24 | 24 | 0 | 286.87 | 5,119,280 | 0 |
| `nkwallet/mask` | 14 | 14 | 0 | 566.51 | 6,758,816 | 0 |
| `nkwallet/arith` | 33 | 33 | 0 | 661.93 | 6,947,648 | 0 |
| `nkwallet/join` | 143 | 143 | 0 | 1,506.89 | 6,969,648 | 0 |
| `nkrefine` | 25 | 25 | 0 | 497.45 | 6,160,184 | 0 |
| `complete9` | 33 | 33 | 0 | 591.86 | 6,719,700 | 0 |
| Standalone audits (`AuditBase`, `AuditArith`, `AuditJoint`, `AuditSolmath10`, `AuditPin10`) | 5 | 5 | 0 | 11.40 | 6,002,304 | 0 |
| **Total / peak** | **3,282** | **3,282** | **0** | **22,300.05** | **7,188,800** | **0** |

## `#print axioms` audit

In [collect_pin10.py](pin10rc/collect_pin10.py), we compiled `AuditBase` (2.09 s, 4,731,504 KiB), `AuditArith` (2.10 s, 4,951,044 KiB), `AuditJoint` (2.48 s, 5,479,304 KiB), [AuditSolmath10.lean](pin10rc/AuditSolmath10.lean) (1.77 s, 3,807,800 KiB), and [AuditPin10.lean](pin10rc/AuditPin10.lean) (2.96 s, 6,002,304 KiB) in empty audit directories with no opened namespaces so Lean printed fully qualified axiom names for every audited declaration (`AuditSolmath10` runs separately from `AuditPin10` because `SolmathFields/FunsExternal.lean` declares `from_residual` in its own namespace).

Across all 283 audited declarations in [axioms-pin10.tsv](pin10rc/receipts/axioms-pin10.tsv), zero declarations depend on `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`. The union of all axioms used equals the exact 86-name baseline in [axioms-pin6.tsv](auditfix/axioms-pin6.tsv) (`86/86`, zero extra axioms), and every declaration shared with [axioms-pin9.tsv](replay/axioms-pin9.tsv) matches its V2-PIN-9 axiom set verbatim (`pin9_shared_diffs = 0`, [axioms-pin10-vs-pin9-diff.tsv](pin10rc/receipts/axioms-pin10-vs-pin9-diff.tsv)).

| Headline declaration | Audit module | Axioms | Baseline check |
| --- | --- | ---: | --- |
| `SolmathFields.Correct.{reduce,add,sub,neg,mul,try_inv,m31_batch_inv,m31_double,quintic_*,decic_*,permute}_correct` (19 theorems) | `AuditSolmath10` | 3 | Standard Lean only |
| `V2.PoolSwap.PoseidonEquiv.solmath_permutation_eq_permute24` | `AuditSolmath10` | 3 | Standard Lean only |
| `AspisV2Pool.solmath_fields.Correct.permute_correct` / `V2.Funds11.Poseidon24Ref.permute24_pool_spec` | `AuditPin10` | 3 | Standard Lean only |
| `V2.Pin10Pool.As2lFrame.as2l_preserves_protected_accounts` / `as2l_limits_disjoint_from_protected_accounts` | `AuditPin10` | 69 | Within baseline |
| `V2.Funds11.physical_custody_w24` / `native_sol_physical_custody_w24` / `legacy_spl_physical_custody_w24` | `AuditPin10` | 69 | Within baseline |
| `V2.NKRefine.Pin9VerifierArith.eq_pin9_red_u64` / `red1_eq_of_lt` | `AuditPin10` | 3 | Standard Lean only |
| `V2.NKRefine.Verifier.verifier_pin8_accepts_implies_acceptsNK` / `verifier_pin8_extracts_nk` | `AuditPin10` | 8 | Within baseline |
| `V2.NKRefine.WalletCode.WalletCodeNK.wallet_privacy` / `browser_privacy` | `AuditPin10` | 26 | Within baseline |
| `V2.NKRefine.PoolCode.cross_crate_binding_24_pin8_pool_eq` | `AuditPin10` | 6 | Within baseline |
| `V2.NKRefine.PoolCode.physicalCustody_code` | `AuditPin10` | 86 | Exact 86/86 match |
| `V2.NKRefine.Closeout8.single8_code` / `pool8_code` / `native_pool8_code` / `spl_pool8_code` | `AuditPin10` | 86 | Exact 86/86 match |
| `V2.Complete9.reachable_honest_payment_accepts_and_settles_pin8` | `AuditPin10` | 83 | Within baseline |
| `V2.Complete9.reachable_step_completeness_pin8` | `AuditPin10` | 19 | Within baseline |
| `V2.Complete9.reachable_wallet_realOut_step_bound_pin8` | `AuditPin10` | 22 | Within baseline |
| `V2.Complete9.v2_pin8_sol_and_spl_realisable9` | `AuditPin10` | 3 | Standard Lean only |
| `V2.Closeout7.single` / `pool7` / `V2.JointWitness.joint_native` / `joint_spl` | `AuditPin10` | 86 | Exact 86/86 match |

## Headline statements and internal changes

No top-level security, soundness, knowledge-extraction, custody, privacy, expiry, or per-step completeness headline statement changed or weakened from V2-PIN-9:

* **Unchanged Pool and Poseidon2 headlines:** `V2.Funds11.Poseidon24Ref.permute24_pool_spec` and all seven downstream Pool hash and invariant theorems; `V2.Funds10.{processAtW24_sound, funds_pin5_w24, payout_requires_proof_w24, funds_pin5_w24_joint}`; `V2.Funds11.{physical_custody_w24, native_sol_physical_custody_w24, legacy_spl_physical_custody_w24, processAtPhysicalW24_preserves_invariant}`; `V2.Expiry6.process_instruction_asq2_not_expired`; and the five ported client-proof modules (`RoundProof`, `ClientPermutation`, `QuadRound`, `WriteBlock`, `RoundStores`).
* **Unchanged verifier, wallet, and composition headlines:** all 12 theorems in `VerifierSourceNK` and all 6 headlines in `VerifierNK` (`verifier_pin8_accepts_implies_acceptsNK`, `verifier_pin8_extracts_nk`); all headlines in `WalletCodeNK`, `PoolCodeNK`, `Single8Code`, `nkmodel.{Pool8,Single8}`, `closeout7`, `jointwit`, and `complete9.Complete9` (`reachable_honest_payment_accepts_and_settles_pin8`, `reachable_step_completeness_pin8`, `reachable_wallet_realOut_step_bound_pin8`, `v2_pin8_sol_and_spl_realisable9`).
* **New headlines added:** the 19 standalone crate correctness theorems in `SolmathFields.Correct`, `V2.PoolSwap.PoseidonEquiv.solmath_permutation_eq_permute24`, `AspisV2Pool.solmath_fields.Correct.permute_correct`, `V2.Pin10Pool.As2lFrame.{create_or_allocate_pda_copy_cpis, as2l_payer_never_vault_and_cpis, as2l_limits_disjoint_from_protected_accounts, as2l_preserves_protected_accounts}`, `V2.Funds5P.setLimits_calls_exact`, and `V2.Funds10.setLimits_effect`.

Three internal intermediate layers changed to reflect the new Rust code while preserving every top-level headline statement:

* **POOLCAP dispatch and deposit-link interfaces (`f10/Dispatch.lean`, `f10/Links.lean`, `funds11/RuntimeLinks.lean`, `compose/AuditProbe.lean`, `funds11/NonVacuity.lean`):** `process_instruction_complete_dispatch` guards its stack-height conjunct by `classifyPoolMagic instruction_data ≠ .as2l` because `AS2L` is permitted via multisig CPI while all other Pool instructions remain transaction-level only; `stack_required` and `no_poolRoot_of_stack_diverges` correspondingly exclude pure-`setLimits` histories; `depositLink`, `NativeDepositLink24`, and `SplDepositLink24` split off the trailing deposit-limits account and include `enforce_deposit_limits_24` in their antecedents while keeping their PIN-9 consequents; and `Event` adds the zero-cash `setLimits` constructor.
* **FOLDPIN and VERCRATE-FULL internal verifier lemmas (`nkrefine/`):** `back_PreparedF5W24_from_proof_with_slices_nk` and `back_final_sumcheck_checks_f5_nk` carry canonicality premises discharged unconditionally from `canonical_scan_f5` inside `back_verify_unobserved_with_slices_nk`, and internal `Pin9VerifierArith`/`Foldpin*` lemmas bridge `AspisV2Pin8.solmath_fields.*` to `AspisV2` through `CrateVerifierEq` and `CrateFieldBridge` (detailed in [VERCRATE-FULL.md](vercrate/VERCRATE-FULL.md)).
* **Security scope outside the Lean replay:** the remaining obligations outside this replay are those listed in [CLOSEOUT8.md](CLOSEOUT8.md#remaining-obligations) and [TRUST-V2.md](TRUST-V2.md) (concrete joint instance with a result-dependent wallet, Solana runtime/allocation/entropy/browser framing premises, independent work-meter accounting alongside concrete SHA-256, Poseidon2, and HKDF bounds, and a formal Lean compute-unit bound alongside the analytical static ELF ceiling above).

## `AS2L` modelling definitions compared with checkpoint links

Below are the full Lean definitions of the three `AS2L` link predicates alongside the adopted V2-PIN-9 checkpoint-link definitions they mirror.

### `V2.Funds10.setLimitsLink` and `V2.Funds10.checkpointLink` (`f10/Links.lean`)

New definition:

```lean
def setLimitsLink (p : PK) (v : Vault) (pre post : State)
    (a : Slice AI) (ix : Bytes) (e : Event) : Prop :=
    ∀ paused md mt master limits authority programdata system expected bump create masterBytes image,
      deposit_limits.decode_set_deposit_limits_instruction_v1 ix = .ok (.Ok (paused, md, mt)) ∧
      Slice.len a = deposit_limits.POOL_V24_SET_DEPOSIT_LIMITS_ACCOUNT_COUNT ∧
      processor.require_unique_accounts a = .ok (.Ok ()) ∧
      Slice.index_usize a 0#usize = .ok master ∧
      Slice.index_usize a 1#usize = .ok limits ∧
      Slice.index_usize a 2#usize = .ok authority ∧
      Slice.index_usize a 3#usize = .ok programdata ∧
      Slice.index_usize a 4#usize = .ok system ∧
      deposit_limits.authenticate_limits_master_v1 p master = .ok (.Ok ()) ∧
      deposit_limits.require_upgrade_authority_v1 p programdata authority = .ok (.Ok ()) ∧
      deposit_limits.pool_v24_deposit_limits_address p master.key = .ok (expected, bump) ∧
      deposit_limits.plan_deposit_limits_account_v1 p master.key limits expected = .ok (.Ok create) ∧
      solana_pubkey.Pubkey.to_bytes master.key = .ok masterBytes ∧
      deposit_limits.encode_deposit_limits_account_v1 bump paused masterBytes md mt = .ok image ∧
      (create = true →
        processor.require_payer_and_system_program authority system = .ok (.Ok ()) ∧
        ∃ sMaster seeds created,
          solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = .ok sMaster ∧
          seeds = Array.to_slice (Array.make 3#usize
            [deposit_limits.POOL_V24_DEPOSIT_LIMITS_SEED, sMaster,
             Array.to_slice (Array.make 1#usize [bump])]) ∧
          processor.create_or_allocate_pda_copy_v1 rt () authority limits system
            deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES p seeds = .ok (.Ok created, ())) ∧
      account_write.write_account_data_v1 limits 0#usize
        deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES (Array.to_slice image) = .ok (.Ok ()) →
      e = .setLimits ∧ v.key ≠ limits.key ∧
      ∃ prep, AtomPoolOwnerWriteRow24 p pre prep ∧ prep v.key = pre v.key ∧
        WriteAccountDataEffect24 prep post limits 0#usize 64#usize (Array.to_slice image)
```

Adopted PIN-9 definition mirrored:

```lean
def checkpointLink (p : PK) (v : Vault) (pre post : State)
    (a : Slice AI) (_ix : Bytes) (_rent : solana_rent.Rent) (e : Event) : Prop :=
    ∀ m c len bytes masterImage ref back s master lanes,
      ∀ (ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24),
      Slice.index_usize a 0#usize = .ok m ∧ Slice.index_usize a 9#usize = .ok c ∧
      AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data m = .ok (.Ok ref, back) ∧
      AspisV2Pool.core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 s =
        .ok (.Ok master) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
        { start := 1#usize, «end» := 9#usize } = .ok lanes ∧
      read_checkpoint_lanes_w24 p m.key master lanes = .ok (.Ok (ck.global_root, ck.lane_sequences)) ∧
      AspisV2Pool.solana_pubkey.Pubkey.to_bytes m.key = .ok ck.master ∧
      ck.deployment_domain = master.identity.deployment_domain ∧
      ck.sequence = master.next_checkpoint_sequence ∧
      (∃ addr, pair_forest.pool_v1_pair_forest_checkpoint_address p m.key
        master.next_checkpoint_sequence = .ok (addr, ck.bump)) ∧
      encode_checkpoint_24 ck = .ok bytes ∧
      (∃ nextSeq, U64.checked_add master.next_checkpoint_sequence 1#u64 = some nextSeq ∧
        aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
          { master with
            has_checkpoint := true,
            next_checkpoint_sequence := nextSeq,
            last_checkpoint_lane_sequences := ck.lane_sequences } = .ok (.Ok masterImage)) ∧
      write_checkpoint_accounts_24 c m len bytes masterImage = .ok (.Ok ()) →
      e = .checkpoint ∧ v.key ≠ c.key ∧ v.key ≠ m.key ∧
      ∃ prep mid, AtomPoolOwnerWriteRow24 p pre prep ∧ prep v.key = pre v.key ∧
        WriteAccountDataEffect24 prep mid c 0#usize 200#usize (Array.to_slice bytes) ∧
        WriteAccountDataEffect24 mid post m 0#usize 384#usize (Array.to_slice masterImage)
```

### `V2.Funds11.NativeSetLimitsLink24` and `V2.Funds11.NativeCheckpointLink24` (`funds11/RuntimeLinks.lean`)

New definition:

```lean
def NativeSetLimitsLink24 (p : PK) (v : Vault)
    (pre post : State) (a : Slice AI) (ix : Bytes) (e : Event) : Prop :=
  ∀ paused md mt master limits authority programdata system expected bump create masterBytes image,
    deposit_limits.decode_set_deposit_limits_instruction_v1 ix = .ok (.Ok (paused, md, mt)) ∧
    Slice.len a = deposit_limits.POOL_V24_SET_DEPOSIT_LIMITS_ACCOUNT_COUNT ∧
    processor.require_unique_accounts a = .ok (.Ok ()) ∧
    Slice.index_usize a 0#usize = .ok master ∧
    Slice.index_usize a 1#usize = .ok limits ∧
    Slice.index_usize a 2#usize = .ok authority ∧
    Slice.index_usize a 3#usize = .ok programdata ∧
    Slice.index_usize a 4#usize = .ok system ∧
    deposit_limits.authenticate_limits_master_v1 p master = .ok (.Ok ()) ∧
    deposit_limits.require_upgrade_authority_v1 p programdata authority = .ok (.Ok ()) ∧
    deposit_limits.pool_v24_deposit_limits_address p master.key = .ok (expected, bump) ∧
    deposit_limits.plan_deposit_limits_account_v1 p master.key limits expected = .ok (.Ok create) ∧
    solana_pubkey.Pubkey.to_bytes master.key = .ok masterBytes ∧
    deposit_limits.encode_deposit_limits_account_v1 bump paused masterBytes md mt = .ok image ∧
    (create = true →
      processor.require_payer_and_system_program authority system = .ok (.Ok ()) ∧
      ∃ sMaster seeds created,
        solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = .ok sMaster ∧
        seeds = Array.to_slice (Array.make 3#usize
          [deposit_limits.POOL_V24_DEPOSIT_LIMITS_SEED, sMaster,
           Array.to_slice (Array.make 1#usize [bump])]) ∧
        processor.create_or_allocate_pda_copy_v1 rt () authority limits system
          deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES p seeds = .ok (.Ok created, ())) ∧
    account_write.write_account_data_v1 limits 0#usize
      deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES (Array.to_slice image) = .ok (.Ok ()) →
    e = .setLimits ∧ v.key ≠ limits.key ∧
    ∃ prep,
      AtomPoolOwnerWriteRow24 p pre prep ∧
      NonPoolNoPoolOwnedForgeRow24 p pre prep ∧
      prep v.key = pre v.key ∧
      WriteAccountDataEffect24 prep post limits 0#usize 64#usize (Array.to_slice image)
```

Adopted PIN-9 definition mirrored:

```lean
def NativeCheckpointLink24 (p : PK) (v : Vault)
    (pre post : State) (a : Slice AI) (_ix : Bytes) (_rent : solana_rent.Rent) (e : Event) : Prop :=
  ∀ m c len bytes masterImage ref back s master lanes,
    ∀ (ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24),
    Slice.index_usize a 0#usize = .ok m ∧ Slice.index_usize a 9#usize = .ok c ∧
    AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data m = .ok (.Ok ref, back) ∧
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s ∧
    aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 s =
      .ok (.Ok master) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
      { start := 1#usize, «end» := 9#usize } = .ok lanes ∧
    read_checkpoint_lanes_w24 p m.key master lanes = .ok (.Ok (ck.global_root, ck.lane_sequences)) ∧
    solana_pubkey.Pubkey.to_bytes m.key = .ok ck.master ∧
    ck.deployment_domain = master.identity.deployment_domain ∧
    ck.sequence = master.next_checkpoint_sequence ∧
    (∃ addr, pair_forest.pool_v1_pair_forest_checkpoint_address p m.key
      master.next_checkpoint_sequence = .ok (addr, ck.bump)) ∧
    encode_checkpoint_24 ck = .ok bytes ∧
    (∃ nextSeq, U64.checked_add master.next_checkpoint_sequence 1#u64 = some nextSeq ∧
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
        { master with
          has_checkpoint := true,
          next_checkpoint_sequence := nextSeq,
          last_checkpoint_lane_sequences := ck.lane_sequences } = .ok (.Ok masterImage)) ∧
    write_checkpoint_accounts_24 c m len bytes masterImage = .ok (.Ok ()) →
    e = .checkpoint ∧ v.key ≠ c.key ∧ v.key ≠ m.key ∧
    ∃ prep mid,
      AtomPoolOwnerWriteRow24 p pre prep ∧
      NonPoolNoPoolOwnedForgeRow24 p pre prep ∧
      prep v.key = pre v.key ∧
      WriteAccountDataEffect24 prep mid c 0#usize 200#usize (Array.to_slice bytes) ∧
      WriteAccountDataEffect24 mid post m 0#usize 384#usize (Array.to_slice masterImage)
```

### `V2.Funds11.SplSetLimitsLink24` and `V2.Funds11.SplCheckpointLink24` (`funds11/RuntimeLinks.lean`)

New definition:

```lean
def SplSetLimitsLink24 (p token sys : PK) (sv : SplVaultSpec24)
    (pre post : State) (a : Slice AI) (ix : Bytes) (e : Event) : Prop :=
  ∀ paused md mt master limits authority programdata system expected bump create masterBytes image,
    deposit_limits.decode_set_deposit_limits_instruction_v1 ix = .ok (.Ok (paused, md, mt)) ∧
    Slice.len a = deposit_limits.POOL_V24_SET_DEPOSIT_LIMITS_ACCOUNT_COUNT ∧
    processor.require_unique_accounts a = .ok (.Ok ()) ∧
    Slice.index_usize a 0#usize = .ok master ∧
    Slice.index_usize a 1#usize = .ok limits ∧
    Slice.index_usize a 2#usize = .ok authority ∧
    Slice.index_usize a 3#usize = .ok programdata ∧
    Slice.index_usize a 4#usize = .ok system ∧
    deposit_limits.authenticate_limits_master_v1 p master = .ok (.Ok ()) ∧
    deposit_limits.require_upgrade_authority_v1 p programdata authority = .ok (.Ok ()) ∧
    deposit_limits.pool_v24_deposit_limits_address p master.key = .ok (expected, bump) ∧
    deposit_limits.plan_deposit_limits_account_v1 p master.key limits expected = .ok (.Ok create) ∧
    solana_pubkey.Pubkey.to_bytes master.key = .ok masterBytes ∧
    deposit_limits.encode_deposit_limits_account_v1 bump paused masterBytes md mt = .ok image ∧
    (create = true →
      processor.require_payer_and_system_program authority system = .ok (.Ok ()) ∧
      ∃ sMaster seeds created,
        solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = .ok sMaster ∧
        seeds = Array.to_slice (Array.make 3#usize
          [deposit_limits.POOL_V24_DEPOSIT_LIMITS_SEED, sMaster,
           Array.to_slice (Array.make 1#usize [bump])]) ∧
        processor.create_or_allocate_pda_copy_v1 rt () authority limits system
          deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES p seeds = .ok (.Ok created, ())) ∧
    account_write.write_account_data_v1 limits 0#usize
      deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES (Array.to_slice image) = .ok (.Ok ()) →
    e = .setLimits ∧ sv.vaultKey ≠ limits.key ∧ sv.mintKey ≠ limits.key ∧
    ∃ prep,
      AtomPoolOwnerWriteRow24 p pre prep ∧
      NonPoolNoPoolOwnedForgeRow24 p pre prep ∧
      SplR2_TokenCpiOwnerWrite24 p token sys pre prep ∧
      (prep = pre ∨
        ∃ limInfos,
          limInfos.val = [authority, limits, system] ∧
          UnseededWritableFrameRow24 limInfos pre prep ∧
          (∀ ai ∈ limInfos.val, ai.key = sv.vaultKey → ai.is_writable = false)) ∧
      WriteAccountDataEffect24 prep post limits 0#usize 64#usize (Array.to_slice image)
```

Adopted PIN-9 definition mirrored (with `CheckpointCpiInfos24`):

```lean
def CheckpointCpiInfos24 (a : Slice AI) (ckInfos : Slice AI) : Prop :=
  ∃ (ckptAI payerAI sysAI : AI) (c0 c1 c2 : AI × (AI → Unit)),
    Slice.index_usize a 9#usize = .ok ckptAI ∧
    Slice.index_usize a 10#usize = .ok payerAI ∧
    Slice.index_usize a 11#usize = .ok sysAI ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone payerAI = .ok c0 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ckptAI = .ok c1 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone sysAI = .ok c2 ∧
    ckInfos = Array.to_slice (Array.make 3#usize [c0.1, c1.1, c2.1])

def SplCheckpointLink24 (p token sys : PK) (sv : SplVaultSpec24)
    (pre post : State) (a : Slice AI) (_ix : Bytes) (_rent : solana_rent.Rent) (e : Event) : Prop :=
  ∀ m c len bytes masterImage ref back s master lanes,
    ∀ (ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24),
    Slice.index_usize a 0#usize = .ok m ∧ Slice.index_usize a 9#usize = .ok c ∧
    AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data m = .ok (.Ok ref, back) ∧
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s ∧
    aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 s =
      .ok (.Ok master) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
      { start := 1#usize, «end» := 9#usize } = .ok lanes ∧
    read_checkpoint_lanes_w24 p m.key master lanes = .ok (.Ok (ck.global_root, ck.lane_sequences)) ∧
    solana_pubkey.Pubkey.to_bytes m.key = .ok ck.master ∧
    ck.deployment_domain = master.identity.deployment_domain ∧
    ck.sequence = master.next_checkpoint_sequence ∧
    (∃ addr, pair_forest.pool_v1_pair_forest_checkpoint_address p m.key
      master.next_checkpoint_sequence = .ok (addr, ck.bump)) ∧
    encode_checkpoint_24 ck = .ok bytes ∧
    (∃ nextSeq, U64.checked_add master.next_checkpoint_sequence 1#u64 = some nextSeq ∧
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
        { master with
          has_checkpoint := true,
          next_checkpoint_sequence := nextSeq,
          last_checkpoint_lane_sequences := ck.lane_sequences } = .ok (.Ok masterImage)) ∧
    write_checkpoint_accounts_24 c m len bytes masterImage = .ok (.Ok ()) →
    e = .checkpoint ∧ sv.vaultKey ≠ c.key ∧ sv.vaultKey ≠ m.key ∧
    ∃ prep mid,
      AtomPoolOwnerWriteRow24 p pre prep ∧
      NonPoolNoPoolOwnedForgeRow24 p pre prep ∧
      SplR2_TokenCpiOwnerWrite24 p token sys pre prep ∧
      (prep = pre ∨
        ∃ ckInfos, CheckpointCpiInfos24 a ckInfos ∧
          UnseededWritableFrameRow24 ckInfos pre prep ∧
          (∀ ai ∈ ckInfos.val, ai.key = sv.vaultKey → ai.is_writable = false)) ∧
      WriteAccountDataEffect24 prep mid c 0#usize 200#usize (Array.to_slice bytes) ∧
      WriteAccountDataEffect24 mid post m 0#usize 384#usize (Array.to_slice masterImage)
```

In `SplSetLimitsLink24`, two details differ from `SplCheckpointLink24`. First, `sv.mintKey ≠ limits.key` is stated explicitly because an `ASDL` write is 64 bytes (`64 ≤ 82`), whereas the 200-byte and 384-byte checkpoint writes exceed 82 bytes and preserve mint decimals by length alone. Second, `limInfos.val = [authority, limits, system]` is written directly rather than wrapped in a `Clone` predicate. We proved both `sv.mintKey ≠ limits.key` and the cloned CPI account list from the translated Rust code in `V2.Pin10Pool.As2lFrame`.

## In-place upgrade steps for devnet and Edgenet

No cluster deployment or upgrade is executed by this release-candidate assembly. Because V2-PIN-10 preserves all existing account layouts, program-derived addresses, and `v9` profile and release bindings, both live V2-PIN-9 clusters can be upgraded in place through `BPFLoaderUpgradeab1e11111111111111111111111` while keeping Registry, Upload, existing pool masters, vaults, lanes, checkpoints, and nullifier markers intact. Clients (`cli_wallet_v2`, `v2-browser-wallet`, and deposit helpers) must append the derived `["aspis-deposit-limits", master]` PDA as the final account of `AS2D` once the Pool upgrade lands; `AS2C` and `ASQ2` keep their exact V2-PIN-9 account lists.

### 1. Devnet in-place upgrade (Ed25519 upgrade authority)

Live V2-PIN-9 devnet programs ([DEVNET9.md](DEVNET9.md)), all governed by upgrade authority `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t`:

* Pool: `HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4` (313,712 bytes on chain; V2-PIN-10 Profile N Pool is 339,864 bytes, requiring `+26,152` bytes extension)
* Verifier: `Co3qeU1zWaLvAZoqgLuYRv8gnKtu5cFBhWFWWAtSuKS4` (857,224 bytes on chain; V2-PIN-10 Profile N Verifier is 732,504 bytes, `-124,720` bytes, no extension needed)
* Registry (`7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip`) and Upload (`6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk`): unchanged

Procedure on devnet:

1. Build the registry-mode Pool ELF (`aspis_pool.so`, 339,864 bytes, SHA-256 `d438bf3c…`) via `verify_published_crate.sh` and build the ID-bound registry-mode Verifier ELF (`aspis_r1_cost_probe_program.so`, 732,504 bytes) via `build_verifier_dual.sh` with `SOLMATH_FIELDS_SOURCE=registry`, `ASPIS_R1_POOL_PROGRAM_ID=HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4`, and `ASPIS_R1_REGISTRY_PROGRAM_ID=7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip`. Confirm the ID-bound verifier differs from canonical `cab01319…` in exactly 64 bytes for the two embedded program IDs.
2. Extend the Pool `ProgramData` account by `26,152` bytes and wait for the next slot (`BPFLoaderUpgradeable` refuses an upgrade in the same slot as an extension):
   `solana program extend HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4 26152 -u devnet -k <UPGRADE_AUTHORITY_KEYPAIR>`
3. Write and upgrade the Pool program in place:
   `solana program deploy <POOL_ELF> --program-id HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4 --upgrade-authority <UPGRADE_AUTHORITY_KEYPAIR> -u devnet -k <UPGRADE_AUTHORITY_KEYPAIR>`
4. Write and upgrade the Verifier program in place (no `extend` needed because 732,504 < 857,224):
   `solana program deploy <VERIFIER_IDBOUND_ELF> --program-id Co3qeU1zWaLvAZoqgLuYRv8gnKtu5cFBhWFWWAtSuKS4 --upgrade-authority <UPGRADE_AUTHORITY_KEYPAIR> -u devnet -k <UPGRADE_AUTHORITY_KEYPAIR>`
5. Read back both `ProgramData` accounts at `finalized` commitment and confirm their SHA-256 digests match the built ELFs and upgrade authority remains `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t`.
6. Deploy updated deposit clients passing the trailing `["aspis-deposit-limits", master]` PDA on `AS2D`, run post-upgrade smoke checks (deposit, checkpoint, transfer, withdrawal, and optionally initialise deposit limits via `AS2L` on the SOL and SPL masters `9CFPBaMvnLsZwaThsAH44PMZ39RCJqGmTSF5jXvqpxJG` and `GGhha4nDjUAy8bWNFQuG2WDM1ckWCEzL8engE2ASYSLW`).

### 2. Edgenet in-place upgrade (post-quantum ML-DSA-44 upgrade authority)

Live V2-PIN-9 Edgenet programs ([EDGENET9.md](EDGENET9.md)), all governed by ML-DSA-44 upgrade authority `EpK5o1nH1Luf2RQ31mmbjS5HwJ36cSJBmxTaZGqGMJns`:

* Pool (carrier variant): `A1QBiZMfVyj2WuV3PmCHzEhASujSoAhsiojM19a8yZcg` (313,712 bytes on chain; V2-PIN-10 Profile N carrier-variant Pool is 339,864 bytes, requiring `+26,152` bytes extension; differs from canonical `d438bf3c…` in exactly 32 bytes for the Edgenet ML-DSA-44 Carrier program ID `BnhsW8pPs7ueDwo3z2dKvPyUxSDyuzn1bD326F2Tdrh1`)
* Verifier (ID-bound): `J9VGSXvAC1t5XgtJHEj5rsBfgQQvfNEm5FS1Q6neXk4T` (857,224 bytes on chain; V2-PIN-10 Profile N Verifier is 732,504 bytes, `-124,720` bytes, no extension needed)
* Registry (`68yiDoLEye3WwbNfqscsMimdLEyDrDsUB91skkUZ2jxU`), Upload (`HdF6SrqhJLyDqFo82GjjYL7s9jVNoYCQPY2VENNrFhoo`), Carrier (`BnhsW8pPs7ueDwo3z2dKvPyUxSDyuzn1bD326F2Tdrh1`), and Carrier2 (`ENeVyyhhqz16TTcxs6MVfr1YXj1MdMDoV44E1rSGJFZW`): unchanged

Procedure on Edgenet (all transactions signed as Solana v2 ML-DSA-44 packets with `pq_ops` through the RPC throttle proxy):

1. Build the registry-mode carrier-variant Pool ELF (patching only the 32-byte Carrier ID to `BnhsW8pPs7ueDwo3z2dKvPyUxSDyuzn1bD326F2Tdrh1`, verifying an exact 32-byte diff against canonical `d438bf3c…`) and the ID-bound registry-mode Verifier ELF (`ASPIS_R1_POOL_PROGRAM_ID=A1QBiZMfVyj2WuV3PmCHzEhASujSoAhsiojM19a8yZcg`, `ASPIS_R1_REGISTRY_PROGRAM_ID=68yiDoLEye3WwbNfqscsMimdLEyDrDsUB91skkUZ2jxU`, verifying an exact 64-byte diff against canonical `cab01319…`).
2. Send a signed ML-DSA-44 v2 `BPFLoaderUpgradeable::ExtendProgram` transaction for `A1QBiZMfVyj2WuV3PmCHzEhASujSoAhsiojM19a8yZcg` by `26,152` bytes and wait for finalisation in a subsequent slot.
3. Upload the carrier-variant Pool ELF into a fresh ML-DSA-44 buffer (`4,200`-byte v2 write chunks) and submit a signed ML-DSA-44 v2 `BPFLoaderUpgradeable::Upgrade` transaction targeting `A1QBiZMfVyj2WuV3PmCHzEhASujSoAhsiojM19a8yZcg` with authority `EpK5o1nH1Luf2RQ31mmbjS5HwJ36cSJBmxTaZGqGMJns`.
4. Upload the ID-bound Verifier ELF into a fresh ML-DSA-44 buffer and submit a signed ML-DSA-44 v2 `BPFLoaderUpgradeable::Upgrade` transaction targeting `J9VGSXvAC1t5XgtJHEj5rsBfgQQvfNEm5FS1Q6neXk4T` with authority `EpK5o1nH1Luf2RQ31mmbjS5HwJ36cSJBmxTaZGqGMJns`.
5. Read back both `ProgramData` accounts at `finalized` commitment to confirm byte-identical ELF SHA-256 digests, unchanged ML-DSA-44 upgrade authority, and zero Ed25519 signers on all upgrade transactions.
6. Update Edgenet deposit clients to append `["aspis-deposit-limits", master]` to `AS2D`, run post-upgrade SOL and SPL deposit, checkpoint, and settlement checks (and optionally set limits via ML-DSA-44 signed `AS2L` on masters `F8fePinsHVFuivrX4BEfA2FemmGCunih3BZby7C5k8UR` and `HiXDnUtGskSgd6hLPj7Z5fRocZD9pwV2x5dcDn5Vxdoa`).

## Reproduction and provenance

Branch `v2-128-pin10rc`, base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, replay source revision `1663b9bd2f84ee8b6103b521e5aed6b14026e2c0`.

To verify the vendored `solmath-fields` 0.1.0 manifest, every ELF and translation digest, the final `cuceil` ceilings, all 3,282 replay receipts, and all 283 audited `#print axioms` declarations inside this repository:

```bash
bash docs/v2-128/pin10rc/pin_check10.sh .
```

To verify the published crates.io `solmath-fields = "=0.1.0"` archive and reproduce both on-chain ELFs in registry mode on `BUILD_HOST`:

```bash
bash docs/v2-128/pin10rc/verify_published_crate.sh <SRC_PIN10_DIR> <OUT_POOL_DIR>
bash docs/v2-128/vercrate/verify_published_crate_verifier.sh <SRC_PIN10_DIR> <OUT_VERIFIER_DIR>
```

To reproduce the clean-room Lean replay and `#print axioms` audit on `BUILD_HOST` with Lean 4.36.0-rc2 on `PATH` and `AENEAS_LEAN` and `BCHLINK_LIB` exported:

```bash
python3 -B docs/v2-128/pin10rc/replay_pin10.py "$MAIN" "$BROWSER" "$JOINT" "$B3MODEL" "$B3RANK" "$PIN9_EMIT" "$POOL_EMIT" "$VER_EMIT" "$OUT" --jobs 4 --mem-high 7G --mem-max 8G --timeout 900 --manifest-out docs/v2-128/pin10rc/SELECTION-PIN10.tsv
python3 -B docs/v2-128/pin10rc/collect_pin10.py "$OUT" --revision "$(git rev-parse HEAD)"
```

All scripts, manifests, ported Lean modules, and scrubbed receipts reside under [docs/v2-128/pin10rc/](pin10rc/) and [docs/v2-128/vercrate/](vercrate/):

* Build and verification scripts: [build_pool_dual.sh](pin10rc/build_pool_dual.sh), [verify_published_crate.sh](pin10rc/verify_published_crate.sh), [build_verifier_dual.sh](vercrate/build_verifier_dual.sh), [verify_published_crate_verifier.sh](vercrate/verify_published_crate_verifier.sh), [pin_check10.sh](pin10rc/pin_check10.sh), [replay_pin10.py](pin10rc/replay_pin10.py), and [collect_pin10.py](pin10rc/collect_pin10.py).
* Manifest and audit modules: [SELECTION-PIN10.tsv](pin10rc/SELECTION-PIN10.tsv), [AuditSolmath10.lean](pin10rc/AuditSolmath10.lean), and [AuditPin10.lean](pin10rc/AuditPin10.lean).
* Receipts: [elf-sha256.tsv](pin10rc/receipts/elf-sha256.tsv), [emit-sha256.tsv](pin10rc/receipts/emit-sha256.tsv), [solmath-crate.tsv](pin10rc/receipts/solmath-crate.tsv), [cu-matrix.tsv](pin10rc/receipts/cu-matrix.tsv), [summary.json](pin10rc/receipts/summary.json), [counts.tsv](pin10rc/receipts/counts.tsv), [cuceil_final.json](pin10rc/receipts/cuceil_final.json), [gates-runs.tsv](pin10rc/receipts/gates-runs.tsv), [cpi_gate.json](pin10rc/receipts/cpi_gate.json), [probes_final.json](pin10rc/receipts/probes_final.json), [worst_cu_final.json](pin10rc/receipts/worst_cu_final.json), [upgrade_nolimits.json](pin10rc/receipts/upgrade_nolimits.json), [matrix_fresh_241.json](pin10rc/receipts/matrix_fresh_241.json), [matrix_upgrade_241.json](pin10rc/receipts/matrix_upgrade_241.json), [matrix_fresh_254.json](pin10rc/receipts/matrix_fresh_254.json), [matrix_upgrade_254.json](pin10rc/receipts/matrix_upgrade_254.json), [runs-pin10.tsv](pin10rc/receipts/runs-pin10.tsv), [axioms-pin10.tsv](pin10rc/receipts/axioms-pin10.tsv), [axioms-pin10-vs-pin9-diff.tsv](pin10rc/receipts/axioms-pin10-vs-pin9-diff.tsv), and [SUMMARY-pin10.txt](pin10rc/receipts/SUMMARY-pin10.txt).
