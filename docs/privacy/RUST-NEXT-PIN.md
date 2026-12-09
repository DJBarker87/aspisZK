PIN READY FOR NEXT PIN AT `61f7a4126a5` (level 1 + level 2 + group (i) + group (ii) + `load_deposit_inputs_v1` Lean-compile fix; group (iii) loop rewrites dropped by owner decision): gate (h) Lean compilation 18/18 PASS across all four re-emitted packages (`ProverAspis` 4/4, `WrapD` 4/4, `AspisShared+AspisX1` 6/6, `AspisX2` 4/4, all sealed, swap=0); quick proofs byte-identical to base (3/3 x 2 feature sets); worst-case verifying-tx CU 1,277,827 (margin 122,173 > 100,000; devnet-format v3 1,275,311 / margin 124,689); 4/4 settlements and 52/52 rejections unchanged; workspace tests 1,521 passed / 11 failed / 33 ignored (exact 11 known failures, 0 new); prover wall-time median flat (+0.03% vs base: base 9.448 s, level 2 9.465 s, pin 9.451 s); 0 new Lean loops, 5 existing loops with body edits; 669 direct / 4,485 transitive modules affected across `SELECTION-PIN-NEXT.tsv` (10,201 non-emission modules).

TARGET LINE: pin-next 20261208; Rust candidate `61f7a4126a5` (base = `61abe449c8f`); prover build = the QUICK build only; the claims are about the 32-bit (wasm32) page build.

# Next-Pin Rust Report (`codex/rust-next-pin-20261208`, tip `61f7a4126a5`)

Branch `codex/rust-next-pin-20261208` (`archive wip/privacy/rust-next-pin`), branched at group (ii) tip `28da81e7445` (level 1 + level 2 + 15 rewrite rows in groups (i) and (ii); group (iii) loop/bit rewrites A-3, A-4, A-8, A-13, E-1, E-2, E-4 dropped by owner decision) plus one Lean-compile fix commit `61f7a4126a5`, followed by the report/repair-table commit and the final `"Re-emitted translations (compile in Lean)"` commit. Nothing is adopted, deployed, or pushed to `origin`. No `SELECTION` / `HEADLINES` table, `README.md`, or `Cargo.lock` was modified; no dependency or library row was added. Host workspace: `OFFLOADS/codex-rust-next-fix-20261208/pin` (sealed Lean roots `base-prover-quick`, `base-wrapd`, `base-verifier`, `base-pool`; all Cargo target directories removed).

## 1. Fix Applied for Lean Compilation (`61f7a4126a5`)

Compiling `OFFLOADS/codex-rust-next-cand-20261208/emit-g2/` (at `28da81e7445`) via `lane_run.py` rev 7 showed `ProverAspis` 4/4 and `AspisShared+AspisX1` 6/6 already compiled cleanly, and only `AspisX2.Funs` failed with a single error in `pair_forest.load_deposit_inputs_v1` (`Invalid match expression: The type of pattern variable 'val3' contains metavariables` / `elabDoMatch: sorryAx is not a matcher`).

Fix in `programs/aspis-pool/src/pair_forest.rs` (commit `61f7a4126a5`):

Before (`28da81e7445`):
```rust
    let pair_leaf = match PoolV1PairLeafWitnessV1::single_output(commitment) {
        Ok(witness) => witness.leaf_digest(),
        Err(error) => Err(error),
    }
    .map_err(|_| PoolV1ProgramError::NonCanonicalLeaf)?;
```

After (`61f7a4126a5`):
```rust
    let pair_leaf = match PoolV1PairLeafWitnessV1::single_output(commitment) {
        Ok(witness) => match witness.leaf_digest() {
            Ok(leaf) => leaf,
            Err(_) => return Err(PoolV1ProgramError::NonCanonicalLeaf.into()),
        },
        Err(_) => return Err(PoolV1ProgramError::NonCanonicalLeaf.into()),
    };
```

Behaviour is identical for every input (including all error values: any `Err` from `single_output` or `leaf_digest` returns `Err(PoolV1ProgramError::NonCanonicalLeaf.into())`). Between `28da81e7445` and `61f7a4126a5`, `AspisX1` and `ProverAspis` emissions are byte-identical, and in `AspisX2` only `pair_forest.load_deposit_inputs_v1` (body-changed) and its now-unused `closure_2` (removed) changed.

## 2. Gate (h): Emitted Lean Compilation (`lane_run.py` rev 7, `pin3`, `6G`/`8G`/`-M7000`, `swap=0`)

Every root was compiled fresh under `OFFLOADS/codex-rust-next-fix-20261208/pin/` with only the new roots and `base-20261125` library roots on `LEAN_PATH`, and sealed after `exit=0`.

| Root / Module | Exit | Wall (s) | Peak RSS (KiB) | Object SHA-256 (16 hex) | Sealed `SHA256SUMS` (16 hex) |
|---|---:|---:|---:|---|---|
| `base-prover-quick`: `ProverAspis.TypesExternal` | 0 | 0.84 | 1,423,268 | `29c77369101d5322` | `e6692b03426e7c0c` |
| `base-prover-quick`: `ProverAspis.Types` | 0 | 4.06 | 1,808,044 | `18283977827e560b` | `e6692b03426e7c0c` |
| `base-prover-quick`: `ProverAspis.FunsExternal` | 0 | 0.90 | 1,475,024 | `da4d8831c9188e76` | `e6692b03426e7c0c` |
| `base-prover-quick`: `ProverAspis.Funs` | 0 | 68.13 | 4,807,828 | `624b0516845d1b51` | `e6692b03426e7c0c` |
| `base-wrapd`: `WrapD.TypesExternal` | 0 | 0.82 | 1,488,808 | `6c040389b1f7c74e` | `9a7138d3e2bc5e2c` |
| `base-wrapd`: `WrapD.Types` | 0 | 1.00 | 1,529,724 | `7e4cc78ae9aaa454` | `9a7138d3e2bc5e2c` |
| `base-wrapd`: `WrapD.FunsExternal` | 0 | 0.89 | 1,515,084 | `82d836ace82c6d19` | `9a7138d3e2bc5e2c` |
| `base-wrapd`: `WrapD.Funs` | 0 | 0.87 | 1,519,040 | `caf4e1be10254be7` | `9a7138d3e2bc5e2c` |
| `base-verifier`: `AspisShared.TypesExternal` | 0 | 0.83 | 1,413,308 | `515f7ec4f07208c6` | `53e6bcaa4141c59b` |
| `base-verifier`: `AspisShared.FunsExternal` | 0 | 0.78 | 1,447,588 | `262663e853a6a7af` | `53e6bcaa4141c59b` |
| `base-verifier`: `AspisX1.TypesExternal` | 0 | 0.80 | 1,447,272 | `7b1e5ee70208040e` | `53e6bcaa4141c59b` |
| `base-verifier`: `AspisX1.Types` | 0 | 3.19 | 1,738,684 | `20b91886707c4e6d` | `53e6bcaa4141c59b` |
| `base-verifier`: `AspisX1.FunsExternal` | 0 | 0.83 | 1,492,192 | `a710cc02460b2ce1` | `53e6bcaa4141c59b` |
| `base-verifier`: `AspisX1.Funs` | 0 | 38.88 | 3,414,908 | `2b07e937b9aba7db` | `53e6bcaa4141c59b` |
| `base-pool`: `AspisX2.TypesExternal` | 0 | 0.82 | 1,479,132 | `c884cd265deaf006` | `cc3e4518cec5972d` |
| `base-pool`: `AspisX2.Types` | 0 | 3.01 | 1,704,396 | `d90d1bf6d84b0745` | `cc3e4518cec5972d` |
| `base-pool`: `AspisX2.FunsExternal` | 0 | 0.90 | 1,498,880 | `4b3d459fc5e45144` | `cc3e4518cec5972d` |
| `base-pool`: `AspisX2.Funs` | 0 | 16.94 | 2,188,716 | `5dc6a8bd9b81ba95` | `cc3e4518cec5972d` |

For `WrapD`, flag form (`emit.sh`) and real wasm32 (`emit_wasm32.sh`) produced byte-identical outputs (`diff -ru` exit 0). The hand-maintained files `WrapD/TypesExternal.lean` and `WrapD/FunsExternal.lean` received only the mechanical update corresponding to `R1PublicChallenges` moving to `aspis_prover::R1PublicChallenges` (replacing the `aspis_z4b_probe...R1PublicChallenges` abbrev with `WideExact` and `QM31` abbrevs in `TypesExternal.lean`, adding the 7-field `toProverR1PublicChallenges` / `fromProverR1PublicChallenges` bridge in `FunsExternal.lean`, and updating `toProverCheck` and `NonDegenerateCheck.accepted`).

## 3. Rust Gates (a)–(e) and Wall-Time at `61f7a4126a5`

### (a) Tests
- `aspis-r1-cost-probe` default: **104 passed, 0 failed, 0 ignored** (exit 0)
- `aspis-r1-cost-probe` `r1p-check` (`RUST_MIN_STACK=16777216`): **178 passed, 0 failed, 2 ignored** (exit 0)
- `aspis-wallet` default: **91 passed, 0 failed, 3 ignored** (exit 0)
- `aspis-wallet` `release-quick`: **91 passed, 0 failed, 3 ignored** (exit 0)
- Workspace `--release --locked --offline -j8 --no-fail-fast`: **1,521 passed, 11 failed, 33 ignored** (exit 101; sorted failure-name diff against base is empty, 0 new failures).

### (b) Quick proofs byte-identical to base
Both `r1p-check,release-quick` and `r1p-check` produced exact base hashes for all 3 reference payments:
- `redemption(1,1,0)`: `eb3a285cba1630f9d6e752d08d9106bdc512063c0d2810dba507ee5aa7cca0bb`
- `redemption(1000,700,300)`: `ebcfbbc044e26cf2e260a0847caa0a8ef29aaa42f99a2e95f1494fcdeaf54b26`
- `transfer(1000,600,350,fee=50)`: `a4450b2a58751d89c60ce26c4be12ea74fc8cd8118bac22bd6d8e321eb5b3faf`

### (c) Programs and (d) Page Wasm vs Group (ii) (`28da81e7445`)

| Artifact | Group (ii) (`28da81e7445`) sha256 / size | Pin (`61f7a4126a5`) sha256 / size | vs Group (ii) |
|---|---|---|---|
| Verifier (`aspis_r1_cost_probe_program.so`) | `66159f41...` / 966,728 B | `66159f41b2627a97...` / 966,728 B | **IDENTICAL** |
| Pool (`aspis_pool.so`) | `0e043b0f...` / 398,416 B | `7066b08864b7f900...` / 398,416 B | **CHANGED** (same size; `load_deposit_inputs_v1` fix) |
| Registry (`aspis_registry.so`) | `5e128d77...` / 209,240 B | `5e128d77cfe82e82...` / 209,240 B | **IDENTICAL** |
| Upload (`aspis_upload.so`) | `9b2ab3d4...` / 25,992 B | `9b2ab3d41695d81b...` / 25,992 B | **IDENTICAL** |
| Devnet-format v3 pool (`aspis_pool.so`) | `895591b8...` / 365,392 B | `31ad377c21a8e545...` / 365,376 B | **CHANGED** (-16 B; `load_deposit_inputs_v1` fix) |
| Verifier without IDs (`sbfv`) | - | `e513f562ac1090e6...` / 966,728 B | rebuilt |
| Page wasm (`demo_solflare_browser_bg.wasm`) | `fdd3ada3...` / 2,016,947 B | `fdd3ada3895929f5...` / 2,016,947 B | **IDENTICAL** |
| Page glue (`demo_solflare_browser.js`) | `77a89e42...` / 50,649 B | `77a89e4286677596...` / 50,649 B | **IDENTICAL** |

### (e) Compute Units, Settlements, and Rejections (verifying tx limit 1,400,000 CU)
- **std**: transfer-0 `1,258,091`, transfer-37 `1,270,296`, withdrawal-0 `1,265,259`, withdrawal-37 `1,277,827` (worst margin **122,173** > 100,000) — identical to group (ii).
- **v3**: transfer-0 `1,256,603`, transfer-37 `1,268,234`, withdrawal-0 `1,263,219`, withdrawal-37 `1,275,311` (worst margin **124,689** > 100,000) — identical to group (ii).
- **4/4 settlements** (vault, payout, destination, token CPI count) and **52/52 rejections** (error values and flags) match base and group (ii) identically.

### Prover Wall-Time Gate (like-for-like, 3 points x 5 runs, `pinstep_det_check` `r1p-check,release-quick`)

| Point | Rev | Runs (ms) | Median | Spread | Delta vs Base | Peak RSS KiB |
|---|---|---|---:|---:|---:|---:|
| base | `61abe449c8f` | 10002, 9442, 9444, 9477, 9448 | **9.448 s** | 0.560 s | +0.00% | 255,712 |
| level 2 | `c3921a6f41b` | 9466, 9422, 9465, 9463, 9476 | **9.465 s** | 0.054 s | +0.18% | 255,676 |
| pin | `61f7a4126a5` | 9453, 9451, 9436, 9437, 9453 | **9.451 s** | 0.017 s | **+0.03%** | 255,636 |

All 15 runs produced identical proof hashes (`eb3a285c`, `ebcfbbc0`, `a4450b2a`) with `swaps=0`. Result: **PASS**.

## 4. Gate (f): Emitted File SHA-256 and Declaration Delta (base `61abe449c8f` -> `61f7a4126a5`)

`AspisShared/{FunsExternal,TypesExternal}.lean` remain unchanged (`352ccc0a...`, `f2dca554...`). All three `TypesExternal.lean` (`AspisX1`, `AspisX2`, `ProverAspis`) are byte-identical to base.

| Module | Tree Path | Pin (`61f7a4126a5`) SHA-256 | Changed vs Base? |
|---|---|---|---|
| `AspisX1.Funs` | `proofs/extracted/relayer-base/verifier/src/AspisX1/Funs.lean` | `a29cb39935ac1d924d61aab55d402cee03851bb18dd975d4d6315f836d0bc14a` | yes |
| `AspisX1.FunsExternal` | `proofs/extracted/relayer-base/verifier/src/AspisX1/FunsExternal.lean` | `5fe775c9e30dfe8d0ca95fcdbd80f6f3b776ffba634f0f6125ee8c63a12b4adb` | yes |
| `AspisX1.Types` | `proofs/extracted/relayer-base/verifier/src/AspisX1/Types.lean` | `1ff833bfdc20c9c16d43a0c542e625ead3f1d16113b75699985d69f53339db10` | yes |
| `AspisX1.TypesExternal` | `proofs/extracted/relayer-base/verifier/src/AspisX1/TypesExternal.lean` | `0ccf622d3e5dc341a3cb7558c56a148fbcfa07043f77f8a77f3783b31b0c35e3` | no |
| `AspisX2.Funs` | `proofs/extracted/pool-v2-notes/src/AspisX2/Funs.lean` | `b4cfd4762703045fa87e7a599f5e67f73cd4bfb34f28f9569c06101c58b79708` | yes |
| `AspisX2.FunsExternal` | `proofs/extracted/pool-v2-notes/src/AspisX2/FunsExternal.lean` | `be8bcde664bc2dd03bdc17a49296391ca11b258441a024c5dbac364ec3aa76c5` | yes |
| `AspisX2.Types` | `proofs/extracted/pool-v2-notes/src/AspisX2/Types.lean` | `07d3d3c653a10fb43c93ae65d3fca634766d1c2885fd9e5ce4afc33f17014c86` | yes |
| `AspisX2.TypesExternal` | `proofs/extracted/pool-v2-notes/src/AspisX2/TypesExternal.lean` | `a7c179fe4bcee70eced4639b7688339e4349e1c68554cdd2eb096ed6aac8b70d` | no |
| `ProverAspis.Funs` | `build/proofs/frozen-pin/pin/packages/client-quick/src/ProverAspis/Funs.lean` | `7d045d7a5aa35fcf51939de3b154f706b53df2dd864d28d101181fc5052cfbef` | yes |
| `ProverAspis.FunsExternal` | `build/proofs/frozen-pin/pin/packages/client-quick/src/ProverAspis/FunsExternal.lean` | `df7924a5f329fddb01187fb7b6f04851165d8e6407aca53662eee6e07b886e52` | yes |
| `ProverAspis.Types` | `build/proofs/frozen-pin/pin/packages/client-quick/src/ProverAspis/Types.lean` | `2763485d6cfbba6ea65ad3272c5e32157b71b8c8203e8b3e24a413afeab73841` | yes |
| `ProverAspis.TypesExternal` | `build/proofs/frozen-pin/pin/packages/client-quick/src/ProverAspis/TypesExternal.lean` | `a92a39d809a3c2ea6900c7ef9c926f2ac34dc30dabbfb3fd1d5d7dbcf125dd58` | no |
| `WrapD.Funs` | `proofs/extracted/page-wrapper/WrapD/Funs.lean` | `d192b47c507c3ecab2077d9b8f2d8f37809bdef357e0c8f0df79542e31371fdd` | comments only |
| `WrapD.Types` | `proofs/extracted/page-wrapper/WrapD/Types.lean` | `d678b7b4d1a280abcdb0d26b78db42ffb94a38728d380743983166f51e27e3a4` | yes |
| `WrapD.FunsExternal_Template` | `proofs/extracted/page-wrapper/WrapD/FunsExternal_Template.lean` | `a816059d3f1005a071b396850653dae2c3ca1eddcb3f7efd7fa3dae41cc15ff1` | yes |
| `WrapD.TypesExternal_Template` | `proofs/extracted/page-wrapper/WrapD/TypesExternal_Template.lean` | `2fb065634ccc35885f13ba22e30119035d51cee1024a8df1940111bc702c3ea6` | yes |

### Declaration & Loop Summary (`docs/privacy/rust-next-pin/`)
- `CHANGED-DECLS-client-quick.tsv`: 56 body-changed, 8 signature-changed, 946 removed, 11 added; externals 69 -> 53 (16 gone, 0 added, 49 referenced).
- `CHANGED-DECLS-verifier.tsv`: 55 body-changed, 4 signature-changed, 33 removed, 15 added; externals 39 -> 29 (10 gone, 0 added, 27 referenced).
- `CHANGED-DECLS-pool.tsv`: 40 body-changed, 1 signature-changed, 23 removed, 6 added; externals 72 -> 57 (15 gone, 0 added, 55 referenced).
- `CHANGED-DECLS-wrapd.tsv`: 1 body-changed, 3 signature-changed, 1 removed, 5 added; template externals 22 -> 23 (1 gone, 2 added).
- `LOOPS.tsv`: **0 new loops**; 5 existing loops with body edits (`sum_high_loop0`, `validate_transition_loop`, `external_linear_lazy_loop0`, `known_node_loop`, `validate_root_page_bytes_loop`).
- `AFFECTED-MODULES.tsv` over `SELECTION-PIN-NEXT.tsv` (10,201 non-emission modules): **669 direct / 4,485 transitive** across all 13 lanes (`completeness` 5/111, `completeness-link` 19/88, `foundations-w32` 0/0, `fund-v3` 71/105, `privacy-only` 173/1,401, `privacy-quick-only` 14/14, `privacy-quick-override` 3/0, `privacy-real-prover` 16/18, `privacy-redirect-support` 5/14, `prover-rust-chain` 163/365, `redirect-page-function` 2/76, `shared` 72/846, `sound-only` 126/1,447).
- `PRIVACY-LANE-WORKLIST.tsv`: **423 modules** (398 direct across privacy/prover/completeness lanes + 25 transitive `shared` under `proofs/privacy/one-payment-relayer`), sorted bottom-up by layer.

## 5. Receipts (host, `MemoryHigh=12G MemoryMax=12G MemorySwapMax=0`, `swaps=0` in all)

| Target | Rev | Exit | Wall | Peak RSS KiB |
|---|---|---:|---|---:|
| `costprobe-default` (104/0/0) | `61f7a4126a5` | 0 | 0:21.37 | 589,672 |
| `costprobe-r1pcheck` (178/0/2) | `61f7a4126a5` | 0 | 9:15.15 | 4,828,540 |
| `aspis-wallet` default / quick (91/0/3 each) | `61f7a4126a5` | 0 / 0 | 0:57.71 / 0:35.21 | 560,996 / 409,796 |
| workspace `--no-fail-fast` (1,521/11/33; 11 known) | `61f7a4126a5` | 101 | 3:50.45 | 854,804 |
| `pinstep_det_check` quick / `r1p-check` | `61f7a4126a5` | 0 / 0 | 0:14.68 / 0:09.85 | 340,688 / 255,300 |
| `build-programs.sh` (4 SBF; rc=1 = pinned hash check) | `61f7a4126a5` | 1 | 0:42.57 | 649,396 |
| verifier without ids (`sbfv`) | `61f7a4126a5` | 0 | 0:01.30 | 199,976 |
| `build-programs-devnet.sh` (v3 pool; rc=1 = hash check) | `61f7a4126a5` | 1 | 0:28.70 | 631,804 |
| `relayer_stage2` CU + 4 settlements + 52 rejections (std / v3) | `61f7a4126a5` | 0 / 0 | 0:00.54 / 0:00.53 | 28,900 / 28,636 |
| page wasm (`_bg.wasm`) | `61f7a4126a5` | 0 | 0:41.08 | 986,864 |
| emission verifier / pool / client-quick | `61f7a4126a5` | 0 / 0 / 0 | 2:32.42 / 2:55.66 / 4:39.63 | 2,521,200 / 2,420,468 / 2,480,812 |
| emission WrapD flag / wasm32 (byte-identical) | `61f7a4126a5` | 0 / 0 | 2:54.35 / 3:24.58 | 726,316 / 931,840 |
| wall-time build base / L2 / pin (`pinstep_det_check`) | `61abe449c8f` / `c3921a6f41b` / `61f7a4126a5` | 0 / 0 / 0 | 0:20.54 / 0:19.09 / 0:19.43 | 587,312 / 592,544 / 594,700 |
| wall-time run (5x each) base / L2 / pin | `61abe449c8f` / `c3921a6f41b` / `61f7a4126a5` | 0 / 0 / 0 | med 9.448 s / 9.465 s / 9.451 s | 255,712 / 255,676 / 255,636 |
