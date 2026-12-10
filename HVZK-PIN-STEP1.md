# HVZK Pin — Step 1 (`gm-hvzk1`)

- **Branch:** `codex/hvzk-pin-20261209` (pushed to `archive` only; `main` untouched)
- **Base (`origin/main`):** `2e674fa393c` (landed pin of 9 December 2026: Rust `61f7a4126a5`, QUICK prover build, 32-bit wasm page, selection `build/proofs/selection/SELECTION-PIN-NEXT.tsv`, 10,207 modules)
- **Ported Rust tip:** `f41a55e53eb` (six cherry-picked commits from `archive/codex/upgrade-mute-20261208` = `0c58ffd18e4..438b0e51649`; no other Rust change)
- **Companion model branch:** `codex/hvzk-model-20261208` at `75bde718c57` (pushed to `archive`; `docs/hvzk-model/PRIVACY-RESTATEMENT.md` corrected per `REVIEW-gm-rvhvzk.md`)
- **Build host & workdir:** `BUILD_USER@BUILD_HOST`, `OFFLOADS/hvzk1-20261209` (every build/test/emission step run inside `systemd-run --user --scope -q -p MemoryMax=8G -p MemoryHigh=6G -p MemorySwapMax=0`, `CARGO_BUILD_JOBS=4`, `--release`; `Swaps: 0` on every step)

---

## 1. Port Summary

### 1.1 Cherry-Picked Commits
The six functional commits from `0c58ffd18e4..a6614e25dfc` (excluding the two branch-specific `REPORT-UPGRADE.md` commits `cdf17d0948e` and `a6614e25dfc`) were cherry-picked verbatim onto `2e674fa393c`:

| # | Original (`upgrade-mute`) | Ported (`hvzk-pin`) | Summary |
|---|---|---|---|
| 1 | `0cab4bf13a3` | `3c575ae387d` | `aspis-statement`: add `build_copy_logup_helper_total` (`logup.rs`), multiply `copy_residual` by `producer_denominator * consumer_denominator` (`pair_forest_copy_terminal.rs`, `pair_forest_semantic_oracle.rs`), switch `build_pool_v1_pair_forest_copy_helper_v1` to total builder |
| 2 | `79e101518b1` | `4fbe3bf7e6f` | `aspis-r1-cost-probe`: remove `no_pole` rejection from `host_semantic.rs` helper closures (`build_with_material`, test fixture copy); retain `#[cfg(all(test, feature = "r1p-check"))]` `forced_pole()` hook |
| 3 | `64763a34164` | `6fe64277679` | `aspis-r1-cost-probe`: `#[cfg(test)]` `chi_hook` (`r1_wire.rs`, `dense.rs`) and `mute_tests.rs` |
| 4 | `9353a5d68ff` | `1e7a61b09c3` | Regenerate the six `relayer-v2` proof fixtures (`r1-s2-proof.bin`) and `SHA256SUMS` |
| 5 | `9ada7d42fe7` | `aa90071bbb5` | Measurement examples `mute_dump.rs` and `mute_timing_quick.rs` (`Cargo.toml`) |
| 6 | `438b0e51649` | `f41a55e53eb` | Doc comment on muted copy degree (9 in claims, bound 25 unchanged) in `pair_forest_semantic_terminal.rs` |

### 1.2 Conflicts and Resolution
- **Manual conflicts:** **0**.
- **Automatic 3-way merge (1 file):** `crates/aspis-statement/src/pool_v1/pair_forest_copy_terminal.rs` auto-merged cleanly during commit 1 (`3c575ae387d`). The base of `codex/upgrade-mute-20261208` (`0c58ffd18e4`) carried unlanded A-3/A-4 rewrites (`popcount_u16`, shift loop in `selector_mask_sum_16`, `shared_prep_bit_tests`), whereas `origin/main` (`2e674fa393c`) kept `mask.count_ones()` and `mask.trailing_zeros()`. Those hunks are disjoint from `copy_residual`; the muted formula `producer_denominator.mul(consumer_denominator).mul(unmuted)` applied cleanly with exact semantics preserved.
- **No other Rust file was changed.**

---

## 2. Build-Host Gate Results

All measurements below were recorded on `BUILD_USER@BUILD_HOST` (`OFFLOADS/hvzk1-20261209`) under `systemd-run --user --scope -q -p MemoryMax=8G -p MemoryHigh=6G -p MemorySwapMax=0 /usr/bin/time -v` with `CARGO_BUILD_JOBS=4` and `RUST_MIN_STACK=67108864`. Every step recorded `Swaps: 0`.

### 2.1 Execution Matrix (Commands, Exit Status, Wall Time, Peak RSS)

| Gate | Source Rev | Exact Command (inside `8G`/`6G`/swap `0` scope) | Exit | Wall | Peak RSS (KiB) | Swap | Outcome |
|---|---|---|---:|---:|---:|---:|---|
| Relayer-v2 regen | `f41a55e53eb` | `cargo run --release -j4 --offline --locked -p aspis-r1-cost-probe --features r1p-check --example relayer_v2_fixtures -- OFFLOADS/hvzk1-20261209/regen-relayer-v2` | 0 | `0:49.52` | `562,872` | 0 | **PASS** — 6/6 proofs & 6/6 public statements byte-identical to `1e7a61b09c3` |
| Proof size dump | `f41a55e53eb` | `cargo run --release -j4 --offline --locked -p aspis-r1-cost-probe --features r1p-check --example mute_dump -- OFFLOADS/hvzk1-20261209/mute-dump` | 0 | `0:08.70` | `255,804` | 0 | **PASS** — transfer & withdrawal packed `55,815 B`, public `1,948 B` |
| `aspis-statement` lib (default) | `f41a55e53eb` | `cargo test -p aspis-statement --release -j4 --offline --locked --lib` | 0 | `0:37.15` | `766,688` | 0 | **PASS** — `319 passed; 0 failed` |
| `aspis-statement` lib (9 deployed opt features) | `f41a55e53eb` | `cargo test -p aspis-statement --release -j4 --offline --locked --lib --features "pool-v1-pair-forest-packed-digest-selector-tensor-audit,pool-v1-pair-forest-binary-copy-weights-audit,pool-v1-pair-forest-endpoint-selector-cache-audit,pool-v1-pair-forest-semantic-factor-audit,pool-v1-pair-forest-pattern-window-audit,pool-v1-pair-forest-copy-tag-dot-basis-audit,pool-v1-pair-forest-copy-finish-dot-basis-audit,pool-v1-pair-forest-packed-range-audit,pool-v1-pair-forest-active-mask-basis-audit"` | 0 | `0:26.61` | `765,616` | 0 | **PASS** — `319 passed; 0 failed` |
| `aspis-r1-cost-probe` lib (`prover release-quick`, incl. `mute_tests`) | `f41a55e53eb` | `RUST_MIN_STACK=67108864 cargo test -p aspis-r1-cost-probe --release -j4 --offline --locked --features "prover release-quick" --lib -- --test-threads=4` | 0 | `21:39.37` | `1,459,604` | 0 | **PASS** — `161 passed; 0 failed; 2 ignored` (all 4 `mute_tests` incl. forced poles pass) |
| `aspis-r1-cost-probe` integration (`prover release-quick`) | `f41a55e53eb` | `RUST_MIN_STACK=67108864 cargo test -p aspis-r1-cost-probe --release -j4 --offline --locked --features "prover release-quick" --test "*" -- --test-threads=4` | 0 | `0:12.88` | `256,708` | 0 | **PASS** — `21 passed; 0 failed` (incl. `aspis_one_tx_statement_binding`, `relayer_fee`) |
| `aspis-r1-cost-probe` pole retry tests (`prover full-check`) | `f41a55e53eb` | `RUST_MIN_STACK=67108864 cargo test -p aspis-r1-cost-probe --release -j4 --offline --locked --features "prover full-check" --lib pole -- --test-threads=4` | 0 | `0:23.15` | `476,636` | 0 | **PASS** — `5 passed; 0 failed` (`pole_on_first_attempt_is_a_rejected_attempt`, `pole_on_eighth_attempt_exhausts_and_publishes_nothing`, `no_pole_is_lean_no_pole_{transfer,withdrawal}`, `copy_row_values_and_no_pole_match_pinned`) |
| Workspace tests (`--no-fail-fast`) | `f41a55e53eb` | `RUST_MIN_STACK=67108864 cargo test --workspace --no-fail-fast --release -j4 --offline --locked -- --test-threads=4` | 101 | `2:33.02` | `465,592` | 0 | **1 new failure** (`r10_semantic_cut`, degree 10 → 18) + **11 pre-existing `main` failures** (see §2.5) |
| Program adapter tests (`aspis,no-entrypoint`, `r2i_real_fixtures`) | `f41a55e53eb` | `ASPIS_R1_POOL_PROGRAM_ID=4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1 ASPIS_R1_REGISTRY_PROGRAM_ID=9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q cargo test -p aspis-r1-cost-probe-program --release -j4 --offline --locked --features "aspis,no-entrypoint" -- --test-threads=1` | 101 | `0:01.82` | `215,632` | 0 | `56 passed; 57 failed` — **0 diff vs `main 2e674fa393c`** (`56 passed; 57 failed`, wall `0:28.68`, RSS `556,348 KiB`) |
| Four v0 Solana programs | `f41a55e53eb` | `bash build/programs/build-programs.sh OFFLOADS/hvzk1-20261209/so-v0` | 1* | `0:58.58` | `650,016` | 0 | **EXPECTED** — Pool, Registry, Upload OK (unchanged); only Verifier hash changed (*exit 1 from `sha256sum -c` on Verifier) |
| Devnet sBPFv3 Pool (`hvzk`) | `f41a55e53eb` | `PATH=OFFLOADS/pool-v3-20261203/toolchain/agave-v4.4.2/bin:$PATH bash build/programs/build-programs-devnet.sh OFFLOADS/hvzk1-20261209/so-v3-hvzk-notgt` | 1* | `0:39.22` | `633,304` | 0 | **UNCHANGED vs `main`** — `31ad377c…` (`e_flags=0x3`), byte-identical to `main 2e674fa393c` (`0:35.49`, RSS `633,584 KiB`; *script still checks 7 Dec `daae4b10…`) |
| Page wasm (fixed path `/var/tmp/aspis-page-build`) | `f41a55e53eb` | `bash build/page/build-page.sh` | 0 | `1:00.00` | `986,228` | 0 | **PASS** — wasm `c1aaff1a…` (`2,054,043 B`), JS `77a89e42…` (unchanged) |
| Prover benchmark build (`main` / `hvzk`) | `2e674fa393c` / `f41a55e53eb` | `cargo build --release -j4 --offline --locked -p aspis-r1-cost-probe --features "prover release-quick" --example mute_timing_quick` | 0 / 0 | `0:26.35` / `0:05.61` | `564,512` / `312,108` | 0 | **PASS** (example staged into `main` copy with no library edits) |
| Prover benchmark (`main` r1, `hvzk` r1, `main` r2, `hvzk` r2) | `2e674fa393c` vs `f41a55e53eb` | `mute_timing_quick 3` (interleaved on idle host) | 0 | `0:19.19` / `0:18.84` / `0:19.03` / `0:19.99` | `256,632` / `256,584` / `256,348` / `256,920` | 0 | **PASS** — combined mean **`+1.63%`** (budget `+10%`) |
| Emission gate (`run_all.sh`) | `f41a55e53eb` | `ASPIS_TOOLS_BIN=OFFLOADS/emission-gate-20261206/fresh-tools-run/build/bin ASPIS_TOOL_HASHES=record bash build/proofs/emission/run_all.sh <src> OFFLOADS/hvzk1-20261209/emit` | 1* | `12:37.61` | `2,521,024` | 0 | **3/3 Charon+Aeneas exit 0**; *exit 1 from `compare.py` (4 files differ: `AspisX1.{Funs,Types}`, `ProverAspis.{Funs,Types}`; Pool `AspisX2` 6/6 identical) |

### 2.2 Regenerated Fixtures and Hashes
Regenerating `crates/aspis-r1-cost-probe/tests/fixtures/relayer-v2` on `BUILD_USER@BUILD_HOST` produced zero byte differences against cherry-picked `1e7a61b09c3` (all six `r1-s2-proof.bin` files stay `57,607 B`; all six `r1-s2-public-asf8.bin` files stay `1,948 B` and unchanged):

| Fixture | `r1-s2-proof.bin` (`main 2e674fa393c`) | `r1-s2-proof.bin` (`hvzk f41a55e53eb`) | `r1-s2-public-asf8.bin` (unchanged) |
|---|---|---|---|
| `transfer-1023` | `5b599e2d745d0d08d7b5f05c71787b550bdd495d6c6c9dd296980fdce80a974d` | `a0f7fdd5776cd1086991ff6548b93288c3046382d79b5ca9b8ada26f97b280c8` | `85e79cf7712e66a8b2a292ac9ca64cd786f2ff808b4e13b32c61e46339011439` |
| `transfer-13` | `7e6d010b77e339fb0728081132273429504c9459c7aee61d4119e665b3565b64` | `d47651e9c5dbf44c50f3f452c6f56751f367a8d5eb4c9ec05c0aae2b8d75e6da` | `562dadfcf4526a7f6e6df34b711c10f074692e16f19c0fd659ba4dfd083db1d4` |
| `transfer-255` | `a1e403015994c862fb67206d67d35ac27a477acb41ba5ac631b1e840441f66ad` | `a3bc0d8fefba7e96370d80ffc330e2df19e03386300adf5b6ff44d4aa6390f5e` | `9049ce885a5c4ba7d293c2ec25cbb603297dfca02f094b19503e9f30c63bbafc` |
| `withdrawal-1023` | `b69fe3d954f2a15820c6bf26bead7f26ccc3105f50a7894bbab387c75df6cd0d` | `9766baf4f0e8f175210d7d78474642bde46324c903f3bbf6c8552822e844b908` | `47b3ba9918728f7b3e027caa89fc0795b531feb52a0bf0b24aa066253f01a395` |
| `withdrawal-13` | `044e761397c06bb96686ec2391011bed3d00dbd7c8136b9d83aeef2020c0fa36` | `a72a71d67df7d271936b00f6ea905b7aab4ff30384040f0071d6d8065e93b353` | `3abec9ca6d45162fd1fe0bc3fd69feb31c4a06930e895ed5624a8af612ff9642` |
| `withdrawal-255` | `fe159dad0c4ad52e5cd8a2a29f07bcca4754e6b0a7feb635a3b3e0cccbe3901b` | `c6fb1694f1d92a37a9770968b6a51bb235b6e79f7a838f6fd8557cc7af4814be` | `a624495b397b6405fa9a8bc6697f5d299d765eafc57b9359aa0053992340a9e3` |

- **`programs/r1-cost-probe/src/r2i_real_fixtures/{transfer,withdrawal}.txt`:** Tested on Linux (`--features aspis,no-entrypoint -- --test-threads=1`) on both `main` (`2e674fa393c`) and `hvzk` (`f41a55e53eb`). Both produce the **exact same** `56 passed; 57 failed` with empty diff (`r2i_real_proof_handlers_and_seeded_mutants` already fails on `main` with `Ok(Err(InvalidInstructionData))` at `mutation == 0`; the other 56 failures are pre-existing `WrongLength` decoding October 2026 `format-adopt-20261019` ASF8 fixtures). Because `r2i_real_fixtures` already predated the landed pin and its external 81-case LiteSVM replay harness is not in this repository, it was not regenerated here.

### 2.3 Proof Size
- Compact proof (`r1-s2-proof.bin`): **`57,607 B`** (unchanged; verified in `mute_tests::a_round_trip_and_length_unchanged` and `mute_timing_quick`).
- Packed one-transaction proof: **`55,815 B`** (unchanged; verified in `mute_dump` and `mute_tests::{a_round_trip_and_length_unchanged,b_forced_pole_proves_and_verifies}`).
- Public ASF8 statement: **`1,948 B`** (unchanged).

### 2.4 Prover Wall Time (`hvzk` vs `main`, Quick Build, Publication Path)
Run on `BUILD_USER@BUILD_HOST` on an idle host in one session, interleaved (`main r1`, `hvzk r1`, `main r2`, `hvzk r2`), 3 fresh-secret runs per fixture per round (6 transfer + 6 withdrawal = 12 runs per build):

| Build | Round | Transfer (`withdrawal=false`, s) | Withdrawal (`withdrawal=true`, s) | Compact Bytes |
|---|---:|---|---|---:|
| `main` (`2e674fa393c`) | 1 | `3.282, 3.185, 3.182` | `3.188, 3.178, 3.159` | `57,607` |
| `hvzk` (`f41a55e53eb`) | 1 | `3.240, 3.147, 3.116` | `3.108, 3.111, 3.107` | `57,607` |
| `main` (`2e674fa393c`) | 2 | `3.240, 3.162, 3.164` | `3.143, 3.146, 3.154` | `57,607` |
| `hvzk` (`f41a55e53eb`) | 2 | `3.356, 3.280, 3.397` | `3.434, 3.257, 3.251` | `57,607` |

| Metric | `main` Mean / Median (s) | `hvzk` Mean / Median (s) | Mean Delta | Median Delta | Budget |
|---|---:|---:|---:|---:|---|
| Transfer (6 runs) | `3.203` / `3.183` | `3.256` / `3.260` | `+1.67%` | `+2.41%` | `+10%` |
| Withdrawal (6 runs) | `3.161` / `3.156` | `3.211` / `3.181` | `+1.58%` | `+0.76%` | `+10%` |
| **Combined (12 runs)** | **`3.182` / `3.171`** | **`3.234` / `3.245`** | **`+1.63%`** | **`+2.33%`** | **`+10%` (PASS)** |

*(Round 1 had `hvzk` slightly faster than `main` at `3.138 s` vs `3.196 s`; round 2 showed modest host-frequency jitter at `3.329 s` vs `3.168 s`. Both mean `+1.63%` and median `+2.33%` are well inside the `+10%` budget.)*

### 2.5 Test Audit (Passing Suites, New Regression, and Pre-Existing `main` Failures)
- **Passing suites (all muted-copy and core prover/statement/program suites green):**
  - `aspis-r1-cost-probe` (`prover release-quick`): **161/161 lib** (2 ignored; includes all 4 `mute_tests`: round trip on two-tx/packed/dense verifiers, forced poles on weighted producer/consumer/zero, tampering, wrong helper row) + **21/21 integration** (`aspis_one_tx_statement_binding`, `relayer_fee`, equivalence tests).
  - `aspis-r1-cost-probe` (`prover full-check`, `pole` filter): **5/5** (`pole_on_first_attempt_is_a_rejected_attempt`, `pole_on_eighth_attempt_exhausts_and_publishes_nothing`, `no_pole_is_lean_no_pole_{transfer,withdrawal}`, `copy_row_values_and_no_pole_match_pinned`).
  - `aspis-r1-cost-probe` (default features): **88/88 lib + 16/16 integration**.
  - `aspis-statement`: **319/319 lib** (default and 9 deployed `optimized-terminal` features); **325/325 lib + 21/21 integration** in workspace run.
  - `aspis-core` (`339/339`, 2 ignored), `aspis-pool` (`62/62`), `aspis-registry` (`20/20`), `aspis-upload` (`8/8`), `aspis-r1-cost-probe-program` default (`1/1`).
- **One new workspace test failure caused by the muted copy lane (not edited per "no other Rust change"):**
  - `crates/aspis-prover/tests/r10_semantic_cut.rs::r10_real_compiler_h1_cut_matches_complete_selected_terminal`: passed on `main 2e674fa393c` (`4 passed; 0 failed`), fails on `hvzk` (`3 passed; 1 failed`) with `source Copy multiplier has degree above ten at Boolean suffix 44`.
  - **Cause:** Lines 258–268 assert `coefficients[11..]` are all zero (the old unmuted degree-10 bound for `eq * active * Pden * Cden`). Muting multiplies `copy_residual` by `Pden * Cden`, so the `h1`-multiplier is `eq * active * (Pden * Cden)^2` of degree **18** (requiring 19 nodes instead of 11, still `≤ 27` inside `SAMPLES = 28`). Follow-up in Step 2 (once Rust test edits are allowed): update the test's degree assertion from 10 (11 nodes) to 18 (19 nodes).
- **11 pre-existing workspace failures on `origin/main` `2e674fa393c` (verified identical on `main`):**
  - `aspis-prover` lib (2): `r11_main_mask_word_order_matches_python_kat` (`cells.len() == 3773 != 3803`), `r13_real_main_codec_preserves_every_non_g_component`.
  - `aspis-verifier` lib & integration (4): `p3f_frozen_full_c2_proof_accepts_through_actual_tag73_verifier_once`, `frozen_strict_work_transfer_dispatches_through_production_checks`, `accepted_v5_proof_matches_the_complete_modeled_event_trace`, `final_query_helper_matches_modeled_tail_for_varied_inputs`.
  - `aspis-xtask` (5): `mainnet_runtime_replay_is_exactly_pinned`, `frozen_obstruction_certificate_is_exact_canonical_and_has_teeth`, and 3 tests in `v5_c_hcopy_right_inverse`.

### 2.6 Solana Program Binaries and Page WebAssembly Hashes

| Artifact | Build Script / Toolchain | `main` (`2e674fa393c`) SHA-256 | `hvzk` (`f41a55e53eb`) SHA-256 | Size (B) | Status |
|---|---|---|---|---:|---|
| `aspis_r1_cost_probe_program.so` (sBPFv0) | `build/programs/build-programs.sh` (Solana 3.1.13 / v1.52 / rustc 1.89) | `66159f41b2627a97801a92c07a221c2f2a6649948c7e5ded1ee1fe88cc3932c1` | `47b183cd78c8de86f88758e2a2532036c1d13d37148b1d2ac3c1d2686883dcb1` | `969,088` | **CHANGED (expected)** |
| `aspis_pool.so` (sBPFv0) | `build/programs/build-programs.sh` | `7066b08864b7f9007debc0c9cef5956b9ef27e32d32d8e6c0a9470196d26fa98` | `7066b08864b7f9007debc0c9cef5956b9ef27e32d32d8e6c0a9470196d26fa98` | `398,416` | **UNCHANGED** |
| `aspis_registry.so` (sBPFv0) | `build/programs/build-programs.sh` | `5e128d77cfe82e82bc7d7a09b1ef8663a0060a8a073fa0c3e05eecda9661bd04` | `5e128d77cfe82e82bc7d7a09b1ef8663a0060a8a073fa0c3e05eecda9661bd04` | `209,240` | **UNCHANGED** |
| `aspis_upload.so` (sBPFv0) | `build/programs/build-programs.sh` | `9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874` | `9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874` | `25,992` | **UNCHANGED** |
| `aspis_pool.so` (devnet sBPFv3, `e_flags=0x3`) | `build/programs/build-programs-devnet.sh` (Agave v4.4.2 / v1.57 / rustc 1.95-dev) | `31ad377c21a8e5451a241cd288657af06d7d555c79592ebf338cb05b43529cba` | `31ad377c21a8e5451a241cd288657af06d7d555c79592ebf338cb05b43529cba` | `365,376` | **UNCHANGED vs `main`** |
| `demo_solflare_browser_bg.wasm` | `build/page/build-page.sh` (fixed `/var/tmp/aspis-page-build`, `nightly-2026-09-17`, `wasm-bindgen 0.2.130`) | `79343d0b3ad1c5d6ba3d7ec03f07e429be3bbb82f8555713fb0597bb11f0dc13` | `c1aaff1a1d560827a295365432709b98fcc5374dd16554af9982079106e3d916` | `2,054,043` | **CHANGED (expected)** |
| `demo_solflare_browser.js` | `build/page/build-page.sh` | `77a89e428667759608975334d862701bb8d97d6a755bcc678d8b84de39287c82` | `77a89e428667759608975334d862701bb8d97d6a755bcc678d8b84de39287c82` | `50,649` | **UNCHANGED** |

*(Confirmed: across all five Solana program binaries, **only the verifier `aspis_r1_cost_probe_program.so` changed**.)*

---

## 3. Emission Impact and Rebuild Set (No Lean Repairs)

### 3.1 Per-Package Charon & Aeneas Receipts
Tools: `OFFLOADS/emission-gate-20261206/fresh-tools-run/build/bin` (`charon` `74bc39ad…`, `charon-driver` `4ed97036…`, `aeneas` `fb983a83…`; `ASPIS_TOOL_HASHES=record`). Total `run_all.sh` wall `12:37.61`, peak RSS `2,521,024 KiB`, swap `0`.

| Package | Namespace | Charon (exit / wall / peak RSS) | Aeneas (exit / wall / peak RSS) | Files Changed vs `main` |
|---|---|---|---|---|
| `verifier` | `AspisX1` | 0 / `0:47.75` / `726,348 KiB` | 0 / `2:17.34` / `2,521,024 KiB` | 2 of 6: `AspisX1/Funs.lean`, `AspisX1/Types.lean` (`AspisShared/*` & `*External` identical) |
| `pool` | `AspisX2` | 0 / `0:58.13` / `726,332 KiB` | 0 / `2:48.23` / `2,185,044 KiB` | **0 of 6 (100% byte-identical)** against `proofs/extracted/pool-v2-notes` |
| `client-quick` | `ProverAspis` | 0 / `2:14.81` / `621,024 KiB` | 0 / `3:27.33` / `2,483,400 KiB` | 2 of 4: `ProverAspis/Funs.lean`, `ProverAspis/Types.lean` (`*External` identical) |

Emitted package hashes (changed files only):
- `verifier/src/AspisX1/Funs.lean`: `a29cb39935ac1d924d61aab55d402cee03851bb18dd975d4d6315f836d0bc14a` → `cd85f8284baf3a88ece093936449caabc8fde9c9efa743b03899f7b81593ec1c`
- `verifier/src/AspisX1/Types.lean`: `1ff833bfdc20c9c16d43a0c542e625ead3f1d16113b75699985d69f53339db10` → `33c67197d143499cab06d342a0c637e845c1714ad84cdf1c1656098e18866a7a` *(4 `Source:` line comments only; 0 semantic changes)*
- `client-quick/src/ProverAspis/Funs.lean`: `7d045d7a5aa35fcf51939de3b154f706b53df2dd864d28d101181fc5052cfbef` → `f1cf4a54361ec0d67b8a60784d257d198fb2ee26055cb0df7f405a7e1db06586`
- `client-quick/src/ProverAspis/Types.lean`: `2763485d6cfbba6ea65ad3272c5e32157b71b8c8203e8b3e24a413afeab73841` → `949298b5247ae1001a6556d9cd0b81f025a03b2dc022fabad1639c8c1a366df9`

### 3.2 Every Changed Lean Definition (44 Semantic Changes + 109 `Source:` Line-Only Shifts)

**Verifier (`AspisX1/Funs.lean` — 1 semantic change):**
1. `[BODY_CHANGED]` `AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.copy_residual`

*(In addition: 73 `Source:` line-only shifts in `AspisX1/Funs.lean` and 4 in `AspisX1/Types.lean`; 0 semantic changes in `AspisX1/Types.lean`.)*

**Client-quick (`ProverAspis/Types.lean` — 5 semantic changes, all `REMOVED`):**
2. `[REMOVED]` `ProverAspis.aspis_statement.logup.LogUpError`
3. `[REMOVED]` `ProverAspis.aspis_statement.logup.LogUpSide`
4. `[REMOVED]` `ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1.closure`
5. `[REMOVED]` `ProverAspis.host_semantic.lean_copy_row_values.closure`
6. `[REMOVED]` `ProverAspis.host_semantic.no_pole.closure`

**Client-quick (`ProverAspis/Funs.lean` — 38 semantic changes: 3 `BODY_CHANGED`, 5 `ADDED`, 30 `REMOVED`):**
- **`BODY_CHANGED` (3):**
  7. `ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.copy_residual`
  8. `ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1`
  9. `ProverAspis.host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error.call_once`
- **`ADDED` (5):**
  10. `ProverAspis.aspis_statement.logup.build_copy_logup_helper_total`
  11. `ProverAspis.aspis_statement.logup.build_copy_logup_helper_total_loop`
  12. `ProverAspis.aspis_statement.logup.build_copy_logup_helper_total_loop.body`
  13. `ProverAspis.aspis_statement.logup.copy_logup_helper_row_total`
  14. `ProverAspis.aspis_statement.logup.copy_logup_helper_term_total`
- **`REMOVED` (30 — unreachable from production roots after removing `no_pole` and switching to total helper):**
  15. `ProverAspis.aspis_statement.logup.build_copy_logup_helper`
  16. `ProverAspis.aspis_statement.logup.build_copy_logup_helper_loop`
  17. `ProverAspis.aspis_statement.logup.build_copy_logup_helper_loop.body`
  18. `ProverAspis.aspis_statement.logup.copy_logup_helper_row`
  19. `ProverAspis.aspis_statement.logup.copy_logup_helper_term`
  20. `ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1.closure.Insts.CoreOpsFunctionFnOnceTupleLogUpErrorPoolV1PairTraceErrorV1`
  21. `ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1.closure.Insts.CoreOpsFunctionFnOnceTupleLogUpErrorPoolV1PairTraceErrorV1.call_once`
  22. `ProverAspis.host_semantic.add_copy_endpoint`
  23. `ProverAspis.host_semantic.add_copy_link`
  24. `ProverAspis.host_semantic.bank_cell`
  25. `ProverAspis.host_semantic.lean_copy_row_values`
  26. `ProverAspis.host_semantic.lean_copy_row_values.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairTraceErrorV1Error`
  27. `ProverAspis.host_semantic.lean_copy_row_values.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairTraceErrorV1Error.call_once`
  28. `ProverAspis.host_semantic.lean_copy_row_values_loop`
  29. `ProverAspis.host_semantic.lean_copy_row_values_loop.body`
  30. `ProverAspis.host_semantic.limb_value`
  31. `ProverAspis.host_semantic.masked_row_clear`
  32. `ProverAspis.host_semantic.no_pole`
  33. `ProverAspis.host_semantic.no_pole.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1Error`
  34. `ProverAspis.host_semantic.no_pole.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1Error.call_once`
  35. `ProverAspis.host_semantic.row_clear`
  36. `ProverAspis.host_semantic.row_clear_loop0`
  37. `ProverAspis.host_semantic.row_clear_loop0.body`
  38. `ProverAspis.host_semantic.row_clear_loop0_loop0`
  39. `ProverAspis.host_semantic.row_clear_loop0_loop0.body`
  40. `ProverAspis.host_semantic.rows_clear`
  41. `ProverAspis.host_semantic.rows_clear_loop`
  42. `ProverAspis.host_semantic.rows_clear_loop.body`
  43. `ProverAspis.host_semantic.trace_cell`
  44. `ProverAspis.host_semantic.tuple_limbs`

*(In addition: 29 `Source:` line-only shifts in `ProverAspis/Funs.lean` and 3 in `ProverAspis/Types.lean`.)*

### 3.3 Direct-Mention Seeds and Reverse Import Closure (`SELECTION-PIN-NEXT.tsv`)
From the 10,207 modules of `build/proofs/selection/SELECTION-PIN-NEXT.tsv`:
- **32 non-emitted modules** directly mention one or more of the 44 changed definitions (and transitively import a semantically changed emitted module):
  - **2 verifier-side seeds** (via `open aspis_statement.pool_v1.pair_forest_copy_terminal`): `AspisSemBCopyResidual`, `AspisSemBEvaluateNative`.
  - **30 prover-side seeds**: `ColumnShape36i`, `CompilerRowCopyHelper22`, `CompilerRowCopyHelperLoop22`, `CompilerRowCopyHelperSum25`, `CompilerRowCopyHelperV1_22`, `CompilerRowCopyPole25`, `CompilerRowCopySummand25`, `CompilerRowCopySummand26`, `CompilerRowEntry34i`, `CompilerRowInactive26d`, `CompilerRowInactive26f`, `CompilerRowPadActive26j`, `CompilerRowPadCanon33d`, `CompilerRowTermEntry31`, `CompilerRowTermHelper31`, `CompilerRowTermLane31`, `CompilerRowWire27e`, `CompilerRowWire27f`, `CpVerifTermCopy`, `I3CopyAttachment`, `I3CopyReadback`, `Pin3ConMaskCopyTotal`, `R2LJoinNoPoleCounterexample`, `R2LRepairHelperMatch`, `R2LS57ModelDef`, `R2LS57Stage6Cols`, `R2LS57Stage6Exec`, `R2LS57Stage6Helper`, `R2LS57Stage6Sum`, `R2LS7Entry`.
- **Reverse import closure of the 32 direct-mention seed modules (Step 2 semantic rebuild set):** **`2,483 modules`** (`2,486` including the 3 semantically changed emitted modules `AspisX1.Funs`, `ProverAspis.Funs`, `ProverAspis.Types`; `2,487` including `AspisX1.Types`):
  - `1,550` modules from the 30 prover-side seeds (`ProverAspis` cone)
  - `+ 933` additional modules from the 2 verifier-side seeds (`AspisSemBCopyResidual`, `AspisSemBEvaluateNative` → verifier soundness & custody cone)
- **Full `.olean` transitive importer cone of all 4 changed emitted files** (including modules that import `AspisX1.{Funs,Types}` or `ProverAspis.{Funs,Types}` without touching any changed definition): **`5,377 modules`** (`5,375` from the 3 semantically changed emitted modules).

Top directories in the **2,483-module** mention-closure rebuild set:
- `proofs/prover-rust/trace-and-checks` (701), `proofs/soundness/verifier-and-pool` (597), `proofs/prover-rust/attempt-effects` (151), `proofs/privacy/many-payments` (141), `proofs/custody/pool-hash-certificates` (135), `proofs/soundness/relayer-updates` (109), `proofs/completeness/real-prover-link` (103), `proofs/privacy/one-payment-relayer` (89), `proofs/prover-rust/attempt-glue` (57), `proofs/redirect-resistance/page-function` (56), `proofs/privacy/real-prover` (50), `proofs/completeness/model` (43), `proofs/prover-rust/folded-sumcheck` (36), `proofs/prover-rust/stage-8-opening` (34), `proofs/soundness/rust-verifier` (28), `proofs/prover-rust/stage-5-7` (24), `proofs/prover-rust/attempt-bridge` (23), `proofs/prover-rust/attempt-core` (22), `proofs/prover-rust/stage-8-prelude` (16), plus 109 across 12 smaller directories.

### 3.4 Comparison with `POLE-IMPACT-NAMED-20261208.txt`
`POLE-IMPACT-NAMED-20261208.txt` lists **173 paths** (all 173 present in `SELECTION-PIN-NEXT.tsv`):
- **Overlap with the 2,483-module closure:** **89 modules** (90 if `AspisX1.Funs` itself is counted).
- **In our 2,483-module closure only (2,394 modules):** transitive downstream importers of the 32 direct-mention seeds (e.g., soundness, custody, completeness, trace-and-checks, and attempt-effects chains) that `POLE-IMPACT-NAMED` omitted because it was a name-grep rather than a reverse import closure.
- **In `POLE-IMPACT-NAMED` only (84 modules, verified 0 missed Rust/Aeneas references):**
  - `1` emitted file (`proofs/extracted/relayer-base/verifier/src/AspisX1/Funs.lean`);
  - `6` mathematical `R0P` model files (`R0P/{Copy,LogUpAssembly,LogUpChain,LogUpFrac,SemRounds,SemAssembly}.lean`) that do not import emitted Rust;
  - `76` mathematical privacy / redirect-resistance model files (`proofs/privacy/certificates/*` 45, `many-payments/*` 11, `one-payment-relayer/*` 7, `real-payment-check/*` 7, `prover-model/*` 2, `redirect-resistance/model-core/*` 2, `selfcheck-bridge/*` 1, `wallet-store/*` 1) referencing model-level pole predicates (`poleTC45`, `PoleCut45`, `poleV`, `Kpole`, etc.) without importing emitted Rust;
  - `1` transcribed-formula file (`proofs/prover-rust/trace-and-checks/lean/CompilerRowPole35c.lean`), which manually transcribes the old `copy_residual` formula rather than referencing the emitted identifier (imported by `ValidJoin43c.lean`).

---

## 4. Model Write-Up Correction (`codex/hvzk-model-20261208`)

On `codex/hvzk-model-20261208`, `docs/hvzk-model/PRIVACY-RESTATEMENT.md` was rewritten per `REVIEW-gm-rvhvzk.md` and pushed to `archive` as commit **`75bde718c57`**:
- Explicitly restricts all claims to the four `R0P` model-only Lean modules (`CopyMuted`, `CopyDegMuted`, `LogUpChainMuted`, `HelperTotal`), with zero Rust connection, zero privacy/HVZK theorems proved, and zero adoption into `SELECTION-*`.
- Lists every open hypothesis and unbridged gap for all four modules (`chi ≠ 0`, `chi ∉ poleSet A lam`, `vdeg_terminalValueMuted → IndDeg 27` glue, `R0P.semantic_sound_closed` hypotheses, probabilistic Fiat-Shamir/FRI/verifier-refinement glue, `CopyLinkBalance`, and Rust/privacy-helper refinement).
- Reframes the release pole-symbol table as a read-only inventory of unproved downstream targets, fixing all specific errors caught in `REVIEW-gm-rvhvzk.md` (`OneSpendFinal.lean:101` `helper_balance_added`; `ValidCovered44` is not deleted, only its `¬ poleTC45` guard; `privacy_many_payments_quick_real_allSlots` stated bound is already `(q+k+n+p)/2^100`; `V1PrivacyHeadlines` `8*epsPole` bounds already-zero `CheckedCut45`, whereas the actual pole term is `1/2^108`).
- Removes all unproved "Restated bound" formulas presented as established theorems.

---

## 5. Remaining Plan for Steps 2 and 3

### Step 2: Re-Emit + Replay + Repairs
**Depends on:** Step 1 sign-off; owner decision on updating `crates/aspis-prover/tests/r10_semantic_cut.rs` (degree 10 → 18) and `build/programs/build-programs*.sh` pinned hashes; read-only `pin3` object cache from `2e674fa393c` on `BUILD_USER@BUILD_HOST`.
1. **Emit & pin packages:** Commit the freshly emitted `AspisX1.{Funs,Types}` and `ProverAspis.{Funs,Types}` (Pool `AspisX2` is byte-identical — zero Pool proof work). Decide whether to keep dead `no_pole` helpers in `host_semantic.rs` (already dropped from `ProverAspis` by Charon reachability) or delete them before locking the final `ProverAspis` emission.
2. **Adopt `R0P` model theorems:** Integrate `proofs/hvzk-model/{CopyMuted,CopyDegMuted,LogUpChainMuted,HelperTotal}.lean` into `proofs/foundations/core/R0P/`, close the missing `vdeg_terminalValueMuted → IndDeg 27` wrapper (`SemVirtualDeg`) and probabilistic/Fiat-Shamir glue (`R0P.MaskProtocol`, `R0P.SemD2Glue`, `R0P.SemD3Glue`) for `laneOfMuted`.
3. **Repair direct-mention seed modules (32 seeds + `CompilerRowPole35c`):**
   - *Verifier (2 seeds):* `AspisSemBCopyResidual` and `AspisSemBEvaluateNative` (update `copy_residual` refinement to `copyResidualMuted`, propagating through the 933-module verifier soundness/custody cone).
   - *Prover (30 seeds + `CompilerRowPole35c`):* replace references to removed `build_copy_logup_helper`/`no_pole`/`LogUpError` with `build_copy_logup_helper_total` and the pole-free `build_with_material.closure_1` in `CompilerRowCopyHelper*`, `CompilerRowWire27{e,f}`, `I3Copy*`, `CpVerifTermCopy`, `Pin3ConMaskCopyTotal`, `R2LRepairHelperMatch`, `R2LJoinNoPoleCounterexample` (retire/replace), `R2LS57Stage6*`, `R2LS7Entry`.
4. **Replay & audit:** Compile focused repaired modules first, then the 2,483-module semantic rebuild cone, then the full 5,377-module `.olean` cone (and one final full `SELECTION` replay in a clean object root) with `#print axioms` verification (`[propext, Classical.choice, Quot.sound]` only) under capped `pin3` lanes.

### Step 3: Rust-to-Model Refinement of the Muted Lane & Privacy Bound Update
**Depends on:** Step 2 green (adopted `R0P` muted-copy soundness & degree glue, repaired `AspisX1` / `ProverAspis` refinement bridges, clean `pin3` replay).
1. **Total-helper Rust refinement:** Prove that `ProverAspis.aspis_statement.logup.build_copy_logup_helper_total` (and `_loop` / `_row_total` / `_term_total`) refines `R0P.HvzkModel.totalHelper`, and that `build_pool_v1_pair_forest_copy_helper_v1` returns `.ok` matching `totalHelper` for **every** `chi` without pole exclusion.
2. **Pole-free attempt-bridge refinement:** Update `R2LRepairHelperModel` (`helperAllSlots23`), `R2LRepairHelperMatch`, and `R2LS57Stage6Helper` so the helper stage never returns `.error .activePole`, retiring `helperClearAllSlots23` and `R2LJoinNoPoleCounterexample`.
3. **Downstream privacy & redirect-resistance restatement (actual Lean proofs):**
   - Drop the `¬ poleTC45` guard inside `ValidCovered44` (`ValidJoin44a`) and `helperClear23` in `OneSpendFinal`.
   - Prove `PoleCut45` empty in `ComposeStop45P` / `ComposeStop46P`, removing the `1/2^108` pole term from `OneSpendFinal` (`privacy_one_spend_final`) and `V1PrivacyHeadlines` (and optionally discharging `epsPole = 0` for `CheckedCut45`).
   - Drop `hasAllSlotsPoleTrace` / `allSlotsCallExtra` in `R2LPAll*` (`R2LPAllOneCall`, `R2LPAllPoleSplit`, `R2LPAllDiverge`, `R2LPAllCampaign`).
   - Prove `Kpole = 0` and `KpolePageOut = 0` in `AspisRREmitPole`, `AspisRREmitFinal`, and `AspisRRPageOutCore`.
4. **Final release verification:** Run verifier SBF CU + LiteSVM adversarial/fidelity gates against the new verifier binary `47b183cd…` (and optionally regenerate `r2i_real_fixtures` via the LiteSVM replay harness), run one clean full-manifest replay + all audits, and update `PIN-RECORD.md` for landing.

## Lead follow-up (9 December 2026)

- `r10_semantic_cut.rs`: degree assertion moved from 10 (11 nodes) to 18 (19 nodes) for the muted h1 multiplier. Per zk-c4's review, no soundness statement or Lean bound uses degree 10 for this multiplier; soundness uses per-variable degree 27 (`proofs/foundations/core/R0P/SemVirtualDeg.lean:14`, `vdeg_terminalValue`).
- OPEN SOUNDNESS OBLIGATIONS of the HVZK pin (not closed by the test edit; step 2 must close them before any soundness claim for the muted pin):
  1. Re-prove `vdeg_terminalValue` (VDeg 27) for the MUTED terminal formula: the whole muted copy term (old non-h1 copy degree + 8 from Pden·Cden) must have per-variable degree at most 27. Round-trip tests are fixture evidence only.
  2. Re-check the pole bad-event term against the muted formula: where Pden·Cden = 0 the muted copy constraint reads 0 = 0, so the accepted relation changes at poles; do not reuse the unmuted pole term.
