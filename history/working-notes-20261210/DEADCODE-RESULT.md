# gm-deadcode Result

Base commit: `a78882d9b34` (`origin/main`, branch `codex/deadcode-20261210`).
All builds, binary comparisons, and tests were executed locally without remote build hosts.

## 1. Warnings Before and After

### A. Timing Example Release Build
Command:
```sh
RUSTFLAGS="" cargo build --release -p aspis-r1-cost-probe --example mute_timing_quick --features prover,release-quick
```

| Crate | Kind | Before | After |
|---|---|---:|---:|
| `aspis-core` | `unexpected_cfgs` (`target_os = "solana"`) | 14 | 0 |
| `aspis-core` | `dead_code` | 3 | 0 |
| `aspis-core` | `unused_imports` | 1 | 0 |
| `aspis-statement` | `unexpected_cfgs` (`target_os = "solana"`) | 49 | 0 |
| `aspis-statement` | `unexpected_cfgs` (`kani`) | 11 | 0 |
| `aspis-statement` | `unexpected_cfgs` (`aeneas_ref`) | 9 | 0 |
| `aspis-statement` | `dead_code` | 27 | 0 |
| `aspis-statement` | `unused_imports` | 6 | 0 |
| `aspis-statement` | `private_interfaces` (`CompiledCopyLink`) | 1 | 0 |
| `aspis-prover` | `unexpected_cfgs` (`kani`) | 21 | 0 |
| `aspis-prover` | `unexpected_cfgs` (`aeneas_ref`) | 1 | 0 |
| `aspis-prover` | `unexpected_cfgs` (`feature = "insecure-profile21-fixture"`) | 1 | 0 |
| `aspis-prover` | `unexpected_cfgs` (`feature = "insecure-profile22-fixture"`) | 1 | 0 |
| `aspis-prover` | `dead_code` | 6 | 0 |
| `aspis-r1-cost-probe` | `unexpected_cfgs` (`aeneas_ref`) | 3 | 0 |
| `aspis-r1-cost-probe` | `unexpected_cfgs` (`kani`) | 3 | 0 |
| `aspis-r1-cost-probe` | `unexpected_cfgs` (`target_os = "solana"`) | 1 | 0 |
| `aspis-r1-cost-probe` | `dead_code` | 39 | 0 |
| `aspis-r1-cost-probe` | `unused_mut` | 5 | 0 |
| `aspis-r1-cost-probe` | `unused_imports` | 3 | 0 |
| `aspis-r1-cost-probe` | `unused_assignments` | 2 | 0 |
| **Total** | | **207** | **0** |

### B. Workspace Build
Command:
```sh
RUSTFLAGS="" cargo build --workspace
```

| Crate | Kind | Before | After |
|---|---|---:|---:|
| `aspis-core` | `unexpected_cfgs` (`target_os = "solana"`) | 14 | 0 |
| `aspis-core` | `dead_code` | 3 | 0 |
| `aspis-core` | `unused_imports` | 1 | 0 |
| `aspis-statement` | `unexpected_cfgs` (`target_os = "solana"`) | 49 | 0 |
| `aspis-statement` | `unexpected_cfgs` (`kani`) | 11 | 0 |
| `aspis-statement` | `unexpected_cfgs` (`aeneas_ref`) | 9 | 0 |
| `aspis-statement` | `dead_code` | 38 | 0 |
| `aspis-statement` | `unused_imports` | 5 | 0 |
| `aspis-statement` | `private_interfaces` (`CompiledCopyLink`) | 1 | 0 |
| `aspis-prover` | `unexpected_cfgs` (`kani`) | 21 | 0 |
| `aspis-prover` | `unexpected_cfgs` (`aeneas_ref`) | 1 | 0 |
| `aspis-prover` | `unexpected_cfgs` (`feature = "insecure-profile21-fixture"`) | 1 | 0 |
| `aspis-prover` | `unexpected_cfgs` (`feature = "insecure-profile22-fixture"`) | 1 | 0 |
| `aspis-prover` | `dead_code` | 9 | 0 |
| `aspis-r1-cost-probe` | `unexpected_cfgs` (`aeneas_ref`) | 3 | 0 |
| `aspis-r1-cost-probe` | `unexpected_cfgs` (`kani`) | 3 | 0 |
| `aspis-r1-cost-probe` | `unexpected_cfgs` (`target_os = "solana"`) | 1 | 0 |
| `aspis-r1-cost-probe` | `dead_code` | 17 | 0 |
| `aspis-r1-cost-probe` | `unused_mut` | 4 | 0 |
| `aspis-r1-cost-probe` | `unused_assignments` | 1 | 0 |
| `aspis-pool` | `dead_code` (default empty feature set) | 128 | 0 |
| `aspis-pool` | `unused_imports` | 3 | 0 |
| `aspis-pool` | `unused_variables` | 3 | 0 |
| `aspis-pool` | `unused_mut` | 1 | 0 |
| `aspis-pool` | `deprecated` | 1 | 0 |
| `aspis-r1-cost-probe-program` | `unexpected_cfgs` (`target_os = "solana"`) | 6 | 0 |
| `aspis-r1-cost-probe-program` | `unused_imports` | 1 | 0 |
| `aspis-verifier` | `dead_code` | 4 | 0 |
| `aspis-verifier` | `deprecated` | 4 | 0 |
| `aspis-xtask` | `dead_code` | 38 | 0 |
| `aspis-xtask` | `deprecated` | 6 | 0 |
| `aspis-xtask` | `unused_imports` | 5 | 0 |
| **Total** | | **393** | **0** |

Additionally, the Cargo manifest warning in `crates/aspis-r1-cost-probe/Cargo.toml` (`invalid feature 'compact-binary' in required-features of target 'readbudget_count'`) was resolved by aligning `readbudget_count` with the other historical retired eight-way examples (`required-features = ["prover", "audit-eight-way"]`).

## 2. `unexpected_cfgs` Declarations Added

Declared via `[lints.rust]` `unexpected_cfgs` `check-cfg` in each crate's `Cargo.toml` (no code paths deleted):
- `crates/aspis-core/Cargo.toml`: `cfg(target_os, values("solana"))`
- `crates/aspis-statement/Cargo.toml`: `cfg(target_os, values("solana"))`, `cfg(kani)`, `cfg(aeneas_ref)`
- `crates/aspis-prover/Cargo.toml`: `cfg(kani)`, `cfg(aeneas_ref)`, `cfg(feature, values("insecure-profile21-fixture", "insecure-profile22-fixture"))`
- `crates/aspis-r1-cost-probe/Cargo.toml`: `cfg(target_os, values("solana"))`, `cfg(kani)`, `cfg(aeneas_ref)`
- `programs/r1-cost-probe/Cargo.toml`: `cfg(target_os, values("solana"))`

## 3. Removed Items (Unreachable in Every Feature Combination and Test)

Source line numbers in deployed-path files were preserved (matching the existing `// Line retained for deployed source locations.` convention in `crates/aspis-r1-cost-probe/src/one_tx.rs`) so embedded `core::panic::Location` metadata remains byte-identical across all deployed binaries.

### `crates/aspis-core`
- `src/circle_merkle.rs`: `pub(crate) fn verify_circle_layer0_opening_from_proof_deferred_canonical_for_depth_and_c2_leaf_bytes` — zero callers across all crates, features, examples, and tests.
- `src/circle_openings.rs`: `pub(crate) fn verify_circle_openings_deferred_canonical` — zero callers across all crates, features, examples, and tests.
- `src/r0/onchain.rs`: unused import `alloc::vec::Vec`.

### `crates/aspis-prover`
- `src/state_only_hiding_rank.rs`: private wrappers `extended_row_pcs_tail_sparse` and `extended_row_public_maps_sparse_atomic_profile21` — superseded by their `_at` forms; zero callers anywhere in the repository.
- `src/state_only_hiding_rank/state_only_claim_aggregation_rank.rs`: `probe_atomic_state_only_compact_claim_rank_with_zero_factor_pad` (inside private submodule) — zero callers anywhere in the repository.

### `crates/aspis-r1-cost-probe`
- `src/fast_pairing.rs`: private items inside private `mod canonical` (`MASK`, `ONES`, `add`, `pair`, `reduce_pair`, `Q::ZERO`, `Q::ONE`, `Q::from_m31`, `Q::add`, `Q::sub`, `Q::half`, `Q::half_pow`, `Q::mul_m31`, `Q::dot`, `Q::neg`, `Q::square`) — zero callers in `fast_pairing.rs` or any test/feature.
- `src/prover.rs`: private `fn tail_samples` — zero callers anywhere; unused import `compact` in `prove_from_semantics`; unneeded `mut` on `value` in `fixture_secret`.
- `src/host_semantic.rs`: `pub fn build` (inside private `mod host_semantic`) — zero callers anywhere (all callers use `build_with_material`).
- `src/host_commitment.rs`: private `Commitment::matches` — zero callers anywhere.
- `src/fast_dots.rs`: unneeded `mut` on `value` (line 46).
- `src/r1_semantic.rs`: unneeded `mut` on `transcript` parameter in `verify_finish` (line 341) and `verify_finish_unobserved` (line 441).
- `src/candidate.rs`: unneeded `mut` on `a` parameter in `query_loop` (line 397).
- `src/dense.rs`: unread assignment `state = hash(&[&state, &[2]])` changed to `let _ = hash(&[&state, &[2]])` (line 138), preserving the call without altering behavior.

### `crates/aspis-statement`
- `src/constraints_v4.rs`: private `fn eq_row` and private `fn compress_opened_tuple` — zero callers anywhere.
- `src/direct_range_hiding_v4.rs`: private `fn lift` — zero callers anywhere.
- `src/trace_v4.rs`: private `append_link`, `append_intra_permutation_links`, `append_sponge_continuation_links`, `append_merkle_level_links`, `append_semantic_ingress_links`, `append_absorption_links`, `append_value_reconstruction_links` — zero callers anywhere (superseded by `copy_links`).
- `src/pool_v1/pair_forest_terminal.rs`: unused import `decode_pool_v1_pair_late_public_statement_v1`.

### `programs/aspis-verifier`
- `src/v7_staged_pair_profile.rs`: `pub(crate) fn emit_accepted_v7_staged_pair_result_v1` and unused import `solana_program::program` — zero callers anywhere (documented as unreachable by any instruction).

### `xtask`
- `src/v5_cu_probe.rs`: completely unused imports (`decode_state_only_polynomial`, `state_only_boundary_sum`, `STATE_ONLY_SUMCHECK_ROUND_BYTES`, `encode_v5_atomic_terminal_context`, `V5AtomicTerminalChallenges`, `V5_CU_REAL_PREFIX_C1_ROOT_OFFSET`, `V5_CU_REAL_PREFIX_C2_ROOT_OFFSET`, `V5_CU_REAL_PREFIX_HEADER_BYTES`, `V5_CU_REAL_PREFIX_INITIAL_B_CLAIM_OFFSET`, `V5_CU_REAL_PREFIX_MAGIC`, `V5_CU_REAL_PREFIX_RESERVED_OFFSET`, `V5_CU_REAL_PREFIX_SUMCHECK_OFFSET`, `V5_CU_REAL_PREFIX_TERMINAL_OFFSET`, `V5_CU_REAL_PREFIX_VERSION`, `V5_RELATION_STRESS_CIRCLE_OFFSET`, `V5_RELATION_STRESS_FINAL_OFFSET`, `V5_RELATION_STRESS_LINE_OFFSET`, `V5_RELATION_STRESS_MIX_OFFSET`, `V5_RELATION_STRESS_OOD_OFFSET`, `V5_RELATION_STRESS_SUMCHECK_OFFSET`).

## 4. Items Gated Behind `cfg(test)` or Feature Flags (Not Deleted)

- `crates/aspis-core/src/circle_prefix.rs`: gated `begin_payment_zerocheck`, `verify_payment_sumcheck_messages` imports behind `#[cfg(not(target_os = "solana"))]`.
- `crates/aspis-core/src/merkle.rs`: gated `verify_radix4_minimal_subtree_prevalidated_in_place` behind `#[cfg(test)]` (called only by unit test at line 1213).
- `crates/aspis-prover/src/state_only_entropy.rs`: gated `ATTEMPT_RESERVATION_DOMAIN` behind `#[cfg(test)]` (test-only since `pv-r4n`).
- `crates/aspis-prover/src/state_only_good_spend.rs`: gated `SpendAttemptBuild` and `run_spend_first_good` behind `#[cfg(test)]`.
- `crates/aspis-prover/src/v5_c_mask.rs`: gated `v5_c_encode_free_coordinates_correspondence` and `v5_c_free_coordinates_correspondence` behind `#[cfg(test)]`.
- `crates/aspis-prover/src/v5_sumcheck_mask.rs`: gated `commitment_coordinates` behind `#[cfg(test)]`.
- `crates/aspis-r1-cost-probe/src/RealR1_client.rs`: gated `Digest32`, `HashFn`, `LegacyHashFn`, `DurableStateOnlyMaskNonceStore` imports behind `#[cfg(feature = "full-check")]`.
- `crates/aspis-r1-cost-probe/src/r1_wire.rs`: gated `validated_values` and `validated_limb` behind `#[cfg(any(feature = "validated-decode", test))]`.
- `crates/aspis-r1-cost-probe/src/candidate.rs`: gated `merkle_tail_two_pass` behind `#[cfg(test)]` (called only by differential tests in `one_tx.rs`).
- `crates/aspis-r1-cost-probe/src/one_tx.rs`: gated `k_of` behind `#[cfg(any(feature = "tight-base", feature = "final-pair-expansion", test))]`; `base_query`, `base_fold`, `base_accumulate`, `base_lanes_tight` behind `#[cfg(any(feature = "tight-base", test))]`; `extension_lanes_tight` behind `#[cfg(test)]`; `query_weight_mle_pairs` behind `#[cfg(any(feature = "final-pair-expansion", test))]`.
- `crates/aspis-r1-cost-probe/src/prover_guard4.rs`: gated `coefficient_index` and `global_column` behind `#[cfg(test)]`.
- `crates/aspis-r1-cost-probe/src/host_sumcheck.rs`: gated `prove_sumcheck`, `prove_round`, `round_values`, `sample_sum` behind `#[cfg(test)]`.
- `crates/aspis-r1-cost-probe/src/host_semantic.rs`: tightened `no_pole`, `rows_clear`, `masked_row_clear`, `row_clear`, `lean_copy_row_values`, `add_copy_link`, `add_copy_endpoint`, `tuple_limbs`, `limb_value`, `trace_cell`, `bank_cell` from `#[cfg(feature = "r1p-check")]` to `#[cfg(all(test, feature = "r1p-check"))]` (called only in tests).
- `crates/aspis-statement/src/constraints_v4.rs`: gated `visit_copy_exceptional_terminal_links`, `visit_copy_terminal_links`, `compose_direct_range_terminal_packed_residuals`, `COPY_ROUTING_EXPANDED_FACTOR_SUPPORT`, `evaluate_exceptional_copy_routing_direct` behind `#[cfg(test)]`.
- `crates/aspis-statement/src/direct_range_hiding_v4.rs`: gated `CM31` import behind `#[cfg(test)]`.
- `crates/aspis-statement/src/poseidon2.rs`: gated `apply_mat4_lazy` behind `#[cfg(any(test, kani, aeneas_ref))]` and `merkle_node_sponge_v2` behind `#[cfg(test)]`.
- `crates/aspis-statement/src/state_only_poseidon.rs`: gated `trace_round_constant`, `trace_round_descriptor` imports behind `#[cfg(test)]`.
- `crates/aspis-statement/src/atomic_state_only_terminal.rs`: gated `AtomicSemanticSelectors` and its impls behind `#[cfg(test)]`.
- `crates/aspis-statement/src/pool_v1/pair_terminal.rs`: gated `M31` import behind `#[cfg(test)]`.
- `crates/aspis-statement/src/pool_v1/pair_trace.rs`: gated `pool_v1_note_commitment` import behind `#[cfg(test)]`.
- `crates/aspis-statement/src/pool_v1/pair_forest_copy_terminal.rs`: gated `alloc::vec` behind `#[cfg(any(test, feature = "pool-v1-pair-forest-copy-selector-tensor-basis-audit"))]`, `selector_mask_sum_16` behind `#[cfg(any(test, not(feature = "pool-v1-pair-forest-active-mask-basis-audit")))]`, and tightened `add_binary_weight`, `EndpointSelectorCache`, `accumulate_endpoint`, `COPY_PATTERN_GROUP_SUPPORT`, `COPY_PATTERN_COORDINATES`, `accumulate_endpoint_pattern_basis` so they are excluded when `pool-v1-pair-forest-copy-selector-tensor-basis-audit` supersedes them outside tests.
- `crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs`: aligned `add_digest_binding_packed`'s `#[cfg(...)]` with `public_digest_packed_row_major` (`not(feature = "pool-v1-pair-forest-packed-digest-selector-tensor-audit")` outside tests).
- `programs/r1-cost-probe/src/lib.rs`: gated `Phase` import behind `#[cfg(feature = "cu-profiling")]`.
- `programs/aspis-pool/src/processor.rs`: gated `POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES` and `NullifierMarkerPreparationV1` behind `#[cfg(feature = "pair-forest-account-evidence")]`; gated `Clock` behind `#[cfg(any(feature = "pair-forest-account-evidence", feature = "pair-afterstate-evidence"))]`.
- `programs/aspis-verifier/src/v7_staged_pair_profile.rs`: gated `AcceptedV7StagedPairAfterstateV1`, `accept_v7_staged_pair_after_full_verification_v1`, `encode_accepted_v7_staged_pair_result_v1`, and their imports behind `#[cfg(test)]`.
- `xtask`: gated test-only helpers/imports in `spend_devnet.rs`, `spend_mainnet_cleanup.rs`, `spend_measure.rs`, and `v5_cu_probe.rs` behind `#[cfg(test)]`.

## 5. Items Intentionally Left in Place (and Why)

1. **`full-check` path (`crates/aspis-r1-cost-probe/Cargo.toml:76-82`, `crates/aspis-r1-cost-probe/src/prover.rs:192-229`, `RealR1_client.rs`, `sim.rs`, etc.)**:
   - **Left intact** per Rule 5.
   - **Why**:
     - `build/proofs/hvzk-landing-20261210/landing_gates.sh` (line 42) explicitly runs `cargo test -p aspis-r1-cost-probe --release --locked --features "prover full-check" --lib pole` (5 pole tests requiring `full-check`).
     - `build/proofs/emission/r1-cost-probe/Cargo.toml` (line 10) declares `full-check = ["r1p-check", "aspis-r1-cost-probe/full-check"]`, and `build/proofs/` cannot be modified.
     - `crates/aspis-wallet/Cargo.toml` (line 13) and `demo-solflare-browser/Cargo.toml` (line 10) also forward `full-check = ["aspis-r1-cost-probe/full-check"]`.
     - `quick-check` / `release-quick` (lines 79-82) are required by the timing example, browser demo, wallet, and client emission scripts.
     - Retaining `full-check` emits zero warnings in both target builds.
2. **`crates/aspis-r1-cost-probe/src/transcript.rs:58` (`state = advances[7];`)**:
   - **Left intact** with `#[allow(unused_assignments)]` on `Transcript::queries`.
   - **Why**: Removing `state = advances[7];` removed 8 SBF machine instructions (64 bytes in `.text`) from `aspis_r1_cost_probe_program.so`, because LLVM did not dead-store-eliminate the 32-byte write after `&state` escaped to `digest`. Retaining it preserves exact byte-identity of the deployed verifier ELF.
3. **`crates/aspis-r1-cost-probe/src/host_semantic.rs` (`BuiltSemantics.challenges`, `BuiltSemantics.state_before_z0`) and `src/host_commitment.rs` (`Commitment.messages`)**:
   - **Left intact** with `#[allow(dead_code)]`.
   - **Why**: Populated inside reachable frozen prover functions (`build_with_material`, `Commitment::build`); removing fields would alter struct layout, drop order, and compiled browser prover output.
4. **`crates/aspis-statement/src/pool_v1/pair_forest_copy_builder.rs` (`RW.pair_first`)**:
   - **Left intact** with `#[allow(dead_code)]`.
   - **Why**: Part of the extracted witness struct `RW` (compared in `#[cfg_attr(test, derive(Debug, PartialEq, Eq))]` and adjacent to Kani/Aeneas code).
5. **`crates/aspis-statement` generated constant tables (`state_only_terminal.rs`, `atomic_state_only_terminal.rs`, `pair_forest_copy_terminal.rs`)**:
   - **Left intact** with `#[allow(dead_code)]` / `#[cfg_attr(not(test), allow(dead_code))]` (and `pub(crate)` visibility on `CompiledCopyEndpoint`/`CompiledCopyLink` to resolve `private_interfaces`).
   - **Why**: Generated constant files are read across different feature combinations and tests; leaving them intact avoids altering generated tables.
6. **`programs/aspis-pool` (`lib.rs`, `processor.rs`, `vault.rs`)**:
   - **Left intact** with `#![cfg_attr(not(feature = "pair-forest-account-evidence"), allow(dead_code))]`, `#[cfg_attr(..., allow(unused_variables, unused_mut))]` on `dispatch_pool_instruction_v1`, and `#[allow(deprecated)]` on `solana_program::system_instruction`.
   - **Why**: `programs/aspis-pool` is a deployed Solana program (`aspis_pool.so`) and Lean-extracted source whose `default = []` feature set disables all instruction dispatch arms; its helpers are reachable under the deployed features (`r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit`), `pair-afterstate-evidence`, or tests.
7. **Solana SDK deprecated imports in `programs/aspis-verifier` and `xtask`**:
   - **Left intact** with `#[allow(deprecated)]` (matching existing repository convention in `programs/r1-cost-probe/src/lib.rs`, `programs/aspis-pool/src/processor.rs`, and `xtask/src/spend_devnet.rs`) so `Cargo.lock` and dependency graphs stay unchanged.
8. **`xtask` test/recovery helpers (`spend_mainnet_journal.rs`, `spend_mainnet_loader.rs`, `spend_devnet/v5.rs`, `spend_mainnet_cleanup.rs`, `spend_measure.rs`, `v5_cu_probe.rs`)**:
   - Retained with `#[cfg_attr(not(test), allow(dead_code))]` / `#[allow(dead_code)]` where structs/methods/variants are exercised by unit tests or retained for operational recovery records.

## 6. Gate Results and Hashes

### Gate (a): Program Binaries (`build/programs/build-programs.sh`)
- **Toolchain note**: The local Solana CLI is `solana-cargo-build-sbf 2.3.0 / platform-tools v1.48 / rustc 1.84.1` (not Solana CLI 3.1.13 / platform-tools v1.52 / rustc 1.89.0 required for the pinned hashes in `build-programs.sh`). Host build-script linking on macOS also required `SDKROOT=/Library/Developer/CommandLineTools/SDKs/MacOSX15.0.sdk` because platform-tools v1.48's `ld` rejects the newer `arm64e.x1-macos` architecture tag in `MacOSX27.2.sdk`. As expected, the local v1.48 toolchain does not reproduce the script's v1.52 hashes even before any change; per Gate 4(a), before vs after hashes were compared on the local machine.
- **Before vs After (100% BYTE-IDENTICAL across all 4 programs)**:

| Program | SHA-256 Before (local v1.48) | SHA-256 After (local v1.48) | Match |
|---|---|---|---|
| `aspis_r1_cost_probe_program.so` | `f6424bc81de5c0dec3b2c1a8f85fc103e9ae48911ecb5bd3089429834d010066` | `f6424bc81de5c0dec3b2c1a8f85fc103e9ae48911ecb5bd3089429834d010066` | IDENTICAL |
| `aspis_pool.so` | `79ec99aefe9f89fbf134777a440cb09e837e4a5341b104e9ae596500a1958742` | `79ec99aefe9f89fbf134777a440cb09e837e4a5341b104e9ae596500a1958742` | IDENTICAL |
| `aspis_registry.so` | `e29256211ea997e84c47de26b5c676589c62e8a2336f25a61aa6d35615061d0b` | `e29256211ea997e84c47de26b5c676589c62e8a2336f25a61aa6d35615061d0b` | IDENTICAL |
| `aspis_upload.so` | `c6017fbf54b134d55c8eeabcdecc774133af54555ac89d0188fa0f639a378545` | `c6017fbf54b134d55c8eeabcdecc774133af54555ac89d0188fa0f639a378545` | IDENTICAL |

### Gate (b): Page WebAssembly (`build/page/build-page.sh`)
- **Toolchain note**: `build/page/build-page.sh` requires `nightly-2026-09-17` (with `rust-src`) and `wasm-bindgen 0.2.130`, neither of which is installed locally, so `build-page.sh` itself could not be executed locally.
- **Local `wasm32-unknown-unknown` verification (`rustc 1.93.0`)**: Built `demo-solflare-browser` with `RUSTFLAGS='--cfg getrandom_backend="wasm_js"' cargo build --release --locked --offline --target wasm32-unknown-unknown --lib` before and after changes:
  - Raw pre-`wasm-bindgen` `.wasm` SHA-256 before: `31cc7a0cb8e18b55cda42b9276383829a2958df457237c78e018b7dca131288b` (2,576,402 bytes)
  - Raw pre-`wasm-bindgen` `.wasm` SHA-256 after: `94d38fa962765bd7faa311d6dcfaa2c0cf9f2b6cf4f2c25515c0d01a50bebd72` (2,576,400 bytes)
  - Section-by-section verification confirms **every standard and non-`name` custom section is 100% byte-identical** (`type`, `import`, `function`, `table`, `memory`, `global`, `export`, `element`, `code` 1,829,977 B, `data` 185,043 B, `__wasm_bindgen_unstable` 228,779 B, `producers`, `target_features`):
    - Stripped (all non-`name` sections) SHA-256 before: `838142f6ae9032309389ee287bdfbf44d6126d5faef1c527c99ccd3f67d6ec60`
    - Stripped (all non-`name` sections) SHA-256 after: `838142f6ae9032309389ee287bdfbf44d6126d5faef1c527c99ccd3f67d6ec60`
    - The only difference in the raw `.wasm` is internal `.llvm.<CGU-hash>` suffixes inside the non-deployed `name` debug section (which `wasm-bindgen` strips when emitting `demo_solflare_browser_bg.wasm`).

### Gate (c): Release Tests
- `cargo test --release -p aspis-r1-cost-probe --no-fail-fast`:
  - Before: 88 lib + 16 integration = 104 passed, 0 failed (exit 0)
  - After: 88 lib + 16 integration = 104 passed, 0 failed (exit 0) — **SAME**
- `cargo test --release -p aspis-prover --lib --no-fail-fast`:
  - Before: 84 passed, 2 failed (`r11_main_mask_word_order_matches_python_kat`, `r13_real_main_codec_preserves_every_non_g_component`), 5 ignored (exit 101; default `--tests` also fails to compile `r9_hash_trace` without `--features insecure-spend-fixture`, unchanged before vs after)
  - After: 84 passed, 2 failed (`r11_main_mask_word_order_matches_python_kat`, `r13_real_main_codec_preserves_every_non_g_component`), 5 ignored (exit 101) — **SAME**
- Additional verification tests run after edits:
  - `cargo test --release -p aspis-r1-cost-probe --features "prover,release-quick" --lib mute_tests`: 4 passed, 0 failed (exit 0)
  - `cargo test --release -p aspis-r1-cost-probe --features "prover,full-check" --lib pole`: 5 passed, 0 failed (exit 0)
  - `cargo check --workspace --tests`: exit 0

### Gate (d): Timing Example (`mute_timing_quick`)
- Before:
  ```
  withdrawal=false quick_prove_seconds=[10.596156125, 6.615854583, 6.974987125] compact_bytes=57607
  withdrawal=true quick_prove_seconds=[10.967931958, 7.965722791, 28.648275167] compact_bytes=57607
  ```
- After:
  ```
  withdrawal=false quick_prove_seconds=[11.63737275, 13.758917292, 6.544459792] compact_bytes=57607
  withdrawal=true quick_prove_seconds=[6.228152083, 11.668276167, 10.326882375] compact_bytes=57607
  ```
