# Release gates for the Pool Poseidon2 swap

This document prepares the runtime, stack, upgrade, packaging, replay and provenance gates needed to fold the `solmath-fields` Pool Poseidon2 swap ([POOLSWAP.md](POOLSWAP.md)) into the next V2 pin alongside the on-chain deposit cap and pause change. Every verification below runs the swapped Pool ELF (`73ee0cbe`, 319,408 bytes) with the pinned [V2-PIN-9](V2-PIN-9.md) verifier (`6c2b434b`), registry (`0ff3ed91`), upload (`cd59a36c`) and delivery-carrier (`79ece80b`) binaries under signed LiteSVM with signature verification enabled and the strict 1,299,999 compute-unit ceiling. No Lean cone replay was executed here; the replay script and manifest are prepared for the single release-point replay after the deposit cap lands.

## Negative suite, lifecycle probes and verifier ceiling

I ran all four PIN-9 runtime harnesses on `BUILD_HOST` in release mode inside capped scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, zero swaps). Across the full 199-test signed negative suite (`v2_pin6_negative`), the swapped Pool ELF matches PIN-9 on every accept and reject decision: all 22 positive controls succeed and all 177 single-check rejections fail with the exact same `InstructionError` variant and custom error code while leaving every protected account unchanged. Of the 199 tests, 161 consume the exact same number of compute units as PIN-9 (`0` CU difference). The 38 tests whose compute cost changes are exclusively deposit (`AS2D`, 32 tests, saving 428,090 to 428,172 CU) and checkpoint (`AS2C`, 6 tests, saving 124,878 to 124,881 CU) paths that reach `permute24_pool`.

| Suite | Scope | PIN-9 (`6e7e3627`) | Full swap (`73ee0cbe`) | Delta | Kind |
|---|---|---:|---:|---:|---|
| Signed negative suite (`negative-swap.json`) | 22 positive, 177 negative | 199 / 199 pass | 199 / 199 pass, 0 status diffs | 0 diffs | Measured |
| Worst-case lifecycle probes (`probes-swap.json`) | Peak `AS2I` (SPL, 10 prefunded PDAs) | 131,999 CU | 131,999 CU | 0 CU | Measured |
| Worst-case lifecycle probes (`probes-swap.json`) | Peak `AS2D` (SPL rollover 127→128, prefunded, 512 B payload) | 761,302 CU | 333,155 CU | −428,147 CU | Measured |
| Worst-case lifecycle probes (`probes-swap.json`) | Peak `AS2C` (max lanes 2<sup>20</sup>, max seq, prefunded) | 272,237 CU | 147,386 CU | −124,851 CU | Measured |
| Pool `ASQ2` worst-case harness (`worst-cu-swap.json`) | 11 cases (peak `pool_rol127_wc_max_odd_prefunded`) | 1,192,845 CU | 1,192,845 CU | 0 CU (11 / 11) | Measured |
| 28-case verifier ceiling set (`cuceil9-swap.json`) | 28 cases (peak `adv_241_wc_max_c2700_pref1_rol_d18_coll`) | 1,194,118 CU | 1,194,118 CU | 0 CU (28 / 28) | Measured |

The ten Pool lifecycle probes in `v2_pin6_probes worst` isolate every worst-case account layout for `AS2I`, `AS2D` and `AS2C`. Initialisation does not hash and stays unchanged, while every deposit and checkpoint drops by the exact Poseidon2 saving.

| Lifecycle probe | PIN-9 CU | Full swap CU | Delta CU | Kind |
|---|---:|---:|---:|---|
| `as2i_spl_all_10_pdas_prefunded` | 131,999 | 131,999 | 0 | Measured |
| `as2i_sol_all_10_pdas_prefunded` | 122,537 | 122,537 | 0 | Measured |
| `as2d_spl_genesis_d13_max_amt_prefunded_page0` | 752,205 | 324,093 | −428,112 | Measured |
| `as2d_spl_rollover_127_fresh` | 758,340 | 330,193 | −428,147 | Measured |
| `as2d_spl_rollover_127_prefunded` | 761,302 | 333,155 | −428,147 | Measured |
| `as2d_spl_rollover_127_prefunded_512b_payload` | 761,302 | 333,155 | −428,147 | Measured |
| `as2d_spl_tree_boundary_last_leaf_fresh` | 754,315 | 326,168 | −428,147 | Measured |
| `as2d_spl_tree_boundary_last_leaf_prefunded` | 757,277 | 329,130 | −428,147 | Measured |
| `as2d_sol_tree_boundary_last_leaf_prefunded` | 749,429 | 321,260 | −428,169 | Measured |
| `as2c_prefunded_max_lanes_max_seq` | 272,237 | 147,386 | −124,851 | Measured |

For the 11-case `v2_pin6_worst_cu` harness and the 28-case `v2_pin9_cuceil` ceiling suite, I ran both the PIN-9 Pool ELF (`6e7e3627`) and the swapped Pool ELF (`73ee0cbe`) against the exact same generated proofs. Every case in both suites reconciled to `0` CU difference and identical proof SHA-256, with `adv_241_wc_max_c2700_pref1_rol_d18_coll` remaining at `1,194,118` CU (`105,882` CU below 1,300,000, `strict_pass = true` on all 28 cases). Compared against the archived [cuceil9.json](pin9/receipts/cuceil9.json), 26 of 28 cases produce identical proofs and identical compute units, while `adv_241_wc_min_c2700_pref1_rol_d18_coll` (`1,192,537` vs `1,192,723` CU) and `adv_254_wc_max_c2700_pref1_rol_d18_coll` (`1,193,607` vs `1,193,334` CU) pick different valid max-capacity proofs because the unpatched prover helper ranks search hits by `total_odd_sibs` rather than the combined odd-sibling and sort objective. Running the identical binary on PIN-9 and swap Pool ELFs confirms `0` CU difference on all 28 cases.

## Stack frames and dynamic stack depth

The sBPF v3 compiler emits 28 stack-frame overflow diagnostics when building `aspis-pool`. Comparing the build logs for the PIN-9 Pool (`frames-pin9.txt`) and the swapped Pool (`frames-swap.txt`) shows that all 28 diagnostic lines are byte-for-byte identical. Twenty-seven belong to legacy R0 prover, opening and verifier functions inside `aspis-core`, and one belongs to the legacy V4 trace builder inside `aspis-statement`. Cargo emits these diagnostics while compiling the dependency libraries before linking `aspis_pool.so`.

| # | Demangled function | Estimated frame (B) | Overflow above 4,096 B | Source crate | Kind |
|---:|---|---:|---:|---|---|
| 1 | `<aspis_core::r0::prover::EncodingDomain>::encode::<QM31>` | 12,736 | +8,640 | `aspis-core` | Measured |
| 2 | `<aspis_core::r0::wire::Reader>::fields::<256>` | 8,320 | +4,224 | `aspis-core` | Measured |
| 3 | `Vec::<[WideExact; 1024]>::extend_trusted::<Map<..., to_coefficients>>` | 32,832 | +28,736 | `aspis-core` | Measured |
| 4 | `aspis_core::r0::fold::fold_message::<WideExact>` | 8,384 | +4,288 | `aspis-core` | Measured |
| 5 | `aspis_core::r0::chord::lift_linear::<WideExact>` | 98,368 | +94,272 | `aspis-core` | Measured |
| 6 | `aspis_core::r0::chord::chord_message::<WideExact>` | 131,328 | +127,232 | `aspis-core` | Measured |
| 7 | `aspis_core::r0::chord::polynomial_pair::<WideExact>` | 98,304 | +94,208 | `aspis-core` | Measured |
| 8 | `aspis_core::r0::encoder::eval_message::<WideExact>` | 16,704 | +12,608 | `aspis-core` | Measured |
| 9 | `<aspis_core::r0::opening::OpeningData>::claim_prime` | 98,432 | +94,336 | `aspis-core` | Measured |
| 10 | `<aspis_core::r0::opening::OpeningData>::total_weights` | 197,120 | +193,024 | `aspis-core` | Measured |
| 11 | `<aspis_core::r0::opening::OpeningData>::interpolant_batch` | 34,240 | +30,144 | `aspis-core` | Measured |
| 12 | `<aspis_core::r0::opening::OpeningData>::weights` | 361,856 | +357,760 | `aspis-core` | Measured |
| 13 | `<aspis_core::r0::opening::OpeningData>::q_weights` | 229,696 | +225,600 | `aspis-core` | Measured |
| 14 | `<aspis_core::r0::wire::OpeningProof>::parse` | 37,248 | +33,152 | `aspis-core` | Measured |
| 15 | `<aspis_core::r0::wire::OpeningProof>::encode` | 10,240 | +6,144 | `aspis-core` | Measured |
| 16 | `<aspis_core::r0::prover::Commitment>::new` | 82,240 | +78,144 | `aspis-core` | Measured |
| 17 | `<aspis_core::r0::transcript::SemanticTranscript>::finish` | 4,544 | +448 | `aspis-core` | Measured |
| 18 | `aspis_core::r0::prover::honest_claims` | 40,256 | +36,160 | `aspis-core` | Measured |
| 19 | `aspis_core::r0::prover::prove` | 188,992 | +184,896 | `aspis-core` | Measured |
| 20 | `aspis_core::r0::prover::quotient` | 328,128 | +324,032 | `aspis-core` | Measured |
| 21 | `aspis_core::r0::prover::v_honest` | 66,752 | +62,656 | `aspis-core` | Measured |
| 22 | `aspis_core::r0::opening::eq_weight` | 65,536 | +61,440 | `aspis-core` | Measured |
| 23 | `aspis_core::r0::opening::indicator` | 32,832 | +28,736 | `aspis-core` | Measured |
| 24 | `aspis_core::r0::verifier::verify` | 41,472 | +37,376 | `aspis-core` | Measured |
| 25 | `aspis_core::r0::verifier::prepare` | 12,992 | +8,896 | `aspis-core` | Measured |
| 26 | `aspis_core::r0::verifier::check_v1` | 75,456 | +71,360 | `aspis-core` | Measured |
| 27 | `aspis_core::r0::verifier::check_v2` | 106,880 | +102,784 | `aspis-core` | Measured |
| 28 | `aspis_statement::trace_v4::build_spend_trace_v4` | 4,224 | +128 | `aspis-statement` | Measured |

Inspecting the unstripped symbol table of the linked swap Pool ELF (`llvm-objdump -t --demangle`) shows 256 `.text` functions and `0` matches for `aspis_core::r0` or `trace_v4::build_spend_trace_v4`, because linker section garbage collection removes every unreferenced library function before producing `aspis_pool.so`. Scanning every `[r10 - offset]` stack reference across all 256 linked `.text` functions in `aspis_pool.so` confirms that zero linked functions exceed the 4,096-byte sBPF v3 frame ceiling; the largest linked frame in the entire binary is `decode_and_validate_inputs_w24` at `2,368` bytes (`1,728` bytes below 4,096).

To measure deepest stack use dynamically on deposits and checkpoints, I built `v2_swap_stack_probe.rs` against LiteSVM with `register-tracing` enabled (`SBF_TRACE_DIR`) and traced four deposit cases and two checkpoint cases on both PIN-9 (`6e7e3627`) and the swapped Pool (`73ee0cbe`). On sBPF v3, each call allocates a fixed 4,096-byte frame `[r10 - 4096, r10)` up to depth 64 (`262,144` bytes total), and LLVM lays out local slots upward from `r10 - 4096`. Measuring the exact call depth, allocated stack span, peak single-frame live bytes `(addr + size) - (r10 - 4096)` and peak cumulative live bytes across simultaneous frames yields identical stack envelopes on every case between PIN-9 and the swap ELF.

| Traced case | Max call depth (/ 64) | Allocated stack (B) | Peak single frame (B / 4,096) | Peak cumulative live (B) | Change vs PIN-9 | Kind |
|---|---:|---:|---:|---:|---|---|
| `as2d_sol_genesis` | 9 | 36,864 | 2,288 | 6,752 | 0 frames, 0 B | Measured |
| `as2d_sol_same_page` | 8 | 32,768 | 2,288 | 6,752 | 0 frames, 0 B | Measured |
| `as2d_spl_genesis_b241` | 10 | 40,960 | 2,288 | 6,752 | 0 frames, 0 B | Measured |
| `as2d_spl_rollover_127_prefunded_512b` | 10 | 40,960 | 2,288 | 6,752 | 0 frames, 0 B | Measured |
| `as2c_sol_checkpoint` | 8 | 32,768 | 1,824 | 7,200 | 0 frames, 0 B | Measured |
| `as2c_spl_checkpoint` | 8 | 32,768 | 1,824 | 7,200 | 0 frames, 0 B | Measured |

The deepest call chain on deposit (`10/64` frames on SPL genesis and rollover, `9/64` on SOL genesis) occurs in the rent-exemption soft-float helper (`fresh_account_creation_amounts_v1 -> __muldf3 -> __multi3`), while the deepest call chain on checkpoint (`8/64` frames) occurs while decoding lane trees (`decode_checkpoint_lane_one_24 -> PairForestLaneState24::decode -> IncrementalMerkleTree24::decode -> decode_digest24_canonical`). The peak single frame on deposit is `load_deposit_inputs_24` (`2,288` B) and on checkpoint is `process_pair_forest_checkpoint_w24` (`1,824` B). Along the swapped Poseidon2 call chain itself, `permute24_pool` occupies frame 6 (`96` B, holding `[solmath_fields::M31; 24]`) and calls the leaf function `solmath_fields::poseidon2::permute` at frame 7 (`424` B, zero further calls), staying well below both the 64-frame call-depth cap and the existing deposit and checkpoint peaks.

## In-place upgrade rehearsal

I rehearsed an in-place upgrade from the PIN-9 Pool ELF (`6e7e3627`) to the swapped Pool ELF (`73ee0cbe`) in signed LiteSVM (`swapgates/v2_swap_upgrade.rs`, receipt [upgrade-rehearsal.json](swapgates/receipts/upgrade-rehearsal.json)) for both a native SOL pool and a legacy SPL token pool (vault authority bump 241). For each asset, two parallel LiteSVM instances start from identical genesis accounts: a control instance stays on PIN-9 throughout, while the rehearsal instance upgrades in place between Phase 1 and Phase 2.

In Phase 1, both instances run `AS2I`, nine `AS2D` deposits across seven lanes (leaving lane 3 empty until after the upgrade), Checkpoint 0, a pre-upgrade `ASQ2` private transfer with fee 37 (creating a live nullifier marker), and Checkpoint 1. I then upgraded the rehearsal instance's Pool program using genuine signed `BPFLoaderUpgradeab1e11111111111111111111111` transactions: first `ExtendProgram` by `10,240` bytes (`2,520` CU), because Solana enforces a 10,240-byte minimum extension when growing a `ProgramData` account by the `5,696`-byte size increase from `313,712` to `319,408` bytes, and then `Upgrade` (`2,370` CU) from a staged buffer holding `73ee0cbe`. After advancing both instances past the one-slot visibility delay, every Pool account matched the PIN-9 control byte for byte while `ProgramData` held `73ee0cbe`.

In Phase 2, both instances execute deposits continuing populated lanes 0 and 2, a genesis deposit creating page 0 in previously empty lane 3, Checkpoint 2 (combining pre-upgrade and post-upgrade lane roots), a private transfer spending a pre-upgrade note against Checkpoint 2, Checkpoint 3, a withdrawal spending the post-upgrade lane-3 deposit, a second withdrawal spending the recipient output of the post-upgrade transfer, and a replay attempt using the pre-upgrade nullifier. After every one of the 21 steps per pool (42 transactions total), the master account, all eight lanes, all root pages, all checkpoints, all nullifier markers, the vault, destination and fee payout accounts matched the PIN-9 control byte for byte, and both instances rejected the pre-upgrade nullifier replay with zero state change.

| Phase 2 step (after upgrade to `73ee0cbe`) | SOL PIN-9 CU | SOL upgraded CU | SOL delta | SPL PIN-9 CU | SPL upgraded CU | SPL delta | State equal | Kind |
|---|---:|---:|---:|---:|---:|---:|---|---|
| `AS2D` lane 0 (continuing PIN-9 frontier) | 738,333 | 310,176 | −428,157 | 747,073 | 318,997 | −428,076 | Byte-identical | Measured |
| `AS2D` lane 3 (fresh genesis page) | 739,951 | 311,760 | −428,191 | 750,744 | 322,607 | −428,137 | Byte-identical | Measured |
| `AS2D` lane 2 (continuing PIN-9 frontier) | 738,250 | 310,176 | −428,074 | 747,146 | 318,999 | −428,147 | Byte-identical | Measured |
| `AS2C` Checkpoint 2 | 265,389 | 140,479 | −124,910 | 266,845 | 141,979 | −124,866 | Byte-identical | Measured |
| `ASQ2` transfer (pre-upgrade note, fee 37) | 1,161,159 | 1,161,159 | 0 | 1,171,588 | 1,171,588 | 0 | Byte-identical | Measured |
| `AS2C` Checkpoint 3 | 265,408 | 140,481 | −124,927 | 265,456 | 140,578 | −124,878 | Byte-identical | Measured |
| `ASQ2` withdrawal (post-upgrade deposit, fee 37) | 1,166,678 | 1,166,678 | 0 | 1,179,047 | 1,179,047 | 0 | Byte-identical | Measured |
| `ASQ2` withdrawal (post-upgrade transfer output, fee 37) | 1,165,148 | 1,165,148 | 0 | 1,175,601 | 1,175,601 | 0 | Byte-identical | Measured |
| Replay of pre-upgrade nullifier | Rejected | Rejected | — | Rejected | Rejected | — | Unchanged | Measured |

## Dependency form for public main

Because `solmath-fields 0.1.0` is not yet published on crates.io, public `main` can consume the unmodified vendored copy already committed at `crates/solmath-fields` (recorded commit `82a505625941e425b56318402111ef3afb2be73a`) as a path dependency:

```toml
# programs/aspis-pool/Cargo.toml
solmath-fields = { path = "../../crates/solmath-fields" }
```

The manifest [solmath-fields-vendor.sha256](swapgates/solmath-fields-vendor.sha256) records the SHA-256 of every file in `crates/solmath-fields`, and [check_solmath_vendor.py](swapgates/check_solmath_vendor.py) verifies the vendored directory against it (and accepts `--upstream DIR` to check byte-identity against an upstream checkout). The full 24-file vendored directory has canonical tree SHA-256 `0a8d0e43540af1b9d7eb4d3e9590a3d49283f117e7e72eedb6436a52991c4de4`, and the 11-file `Cargo.toml` published subset (`Cargo.toml`, `README.md`, `LICENSE-APACHE`, `LICENSE-MIT`, `src/**`, `tests/**`) has tree SHA-256 `c91f0f3778f46e8f1a5d474e164e30aee59bd11062d73231821001b8061f054b` (both computed).

Once `solmath-fields 0.1.0` is published on crates.io, switching away from the vendored copy takes two changes (automated by [switch_to_crates_io.py](swapgates/switch_to_crates_io.py)):

1. In `programs/aspis-pool/Cargo.toml`, replace `solmath-fields = { path = "../../crates/solmath-fields" }` with `solmath-fields = "=0.1.0"`.
2. In `Cargo.lock`, replace the path `[[package]]` entry for `solmath-fields` (which lists its three Plonky3 development dependencies) with the registry `source` and published `.crate` `checksum`:

```toml
[[package]]
name = "solmath-fields"
version = "0.1.0"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "<published_crate_sha256>"
```

I tested both dependency forms offline on `BUILD_HOST` by packaging the 11 published files of `crates/solmath-fields` into a `.crate` tarball (`24f4793d13f0bd42f34e783ead8b1e4a1e5efd1b43be1e5e7eb994a32c61f6e6`), serving it alongside the locked dependencies through a local Cargo directory mirror, removing `crates/solmath-fields` from the registry-mode source tree, and running `cargo-build-sbf --tools-version v1.57 --arch v3 --offline -j 2 -- --locked`.

| Build configuration | Dependency form | Pool ELF size (B) | Pool ELF SHA-256 | `.rodata` (11,512 B) | Lifecycle probes (10 cases) | Kind |
|---|---|---:|---|---|---|---|
| Default (`codegen-units = 16`) | Vendored path | 319,408 | `73ee0cbe286f899f82e6b38a9bd13e212b0b68f20f66d5aa94b545935c3c455e` | Identical | Baseline | Measured |
| Default (`codegen-units = 16`) | Crates.io registry + checksum | 319,408 | `fd806da443ebb84e421209deebe42ce502bbcecd5986028654c7919e105d7dab` | Byte-identical | 0 CU delta | Measured |
| `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1` | Vendored path | 319,408 | `fd806da443ebb84e421209deebe42ce502bbcecd5986028654c7919e105d7dab` | Byte-identical | 0 CU delta | Measured |
| `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1` | Crates.io registry + checksum | 319,408 | `fd806da443ebb84e421209deebe42ce502bbcecd5986028654c7919e105d7dab` | Byte-identical | 0 CU delta | Measured |

Under Cargo's default multi-CGU release build (`codegen-units = 16`), changing `solmath-fields` from a path package to a registry package alters Cargo's crate metadata hash, which permutes CGU link ordering inside `.text` (`73ee0cbe` versus `fd806da4`) even though `.rodata` is byte-identical (zero embedded source paths), `.text` has the exact same byte length (`307,376` B) and all ten lifecycle probes consume identical compute units. Setting `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1` (or `codegen-units = 1` in `[profile.release]`) removes that CGU ordering dependence and makes the vendored-path and crates.io-registry Pool ELFs strictly byte-identical (`fd806da443ebb84e421209deebe42ce502bbcecd5986028654c7919e105d7dab`). Public `main` should therefore pin `codegen-units = 1` for the Pool release build so switching to crates.io later leaves the compiled Pool ELF byte-identical.

## Pool-cone Lean replay plan

Within the pinned [SELECTION-PIN9.tsv](replay/SELECTION-PIN9.tsv) dependency DAG, the closure of `pool8_code` (`nkrefine.Single8Code`) contains `1,968` modules (computed). Exactly `299` modules depend transitively on `AspisV2Pool` ([pool_cone_299.tsv](swapgates/receipts/pool_cone_299.tsv)), and `1,669` modules are independent of `AspisV2Pool` ([pool_unchanged_1669.tsv](swapgates/receipts/pool_unchanged_1669.tsv)). Including the seven new swap proof modules (`SolmathFields.Types`, `SolmathFields.Funs`, `Poseidon`, `poolswap.CratePool`, `poolswap.PoolPermute`, `poolswap.PoseidonEquiv`, `poolswap.PoseidonEquivPool`) and the standalone audit module [AuditPoolSwap.lean](swapgates/AuditPoolSwap.lean) gives `307` modules to compile into a fresh output directory.

| Package | Cone modules | Unchanged modules | REPLAY9 cone wall (s) | REPLAY9 cone peak RSS (KiB) | Peak module | Kind |
|---|---:|---:|---:|---:|---|---|
| `nkmodel` | 7 | 17 | 25.20 | 5,087,172 | `nkmodel.ChronoNK` | Computed from REPLAY9 |
| `nkrefine` | 10 | 5 | 237.99 | 6,088,988 | `nkrefine.VerifierCopyNK` | Computed from REPLAY9 |
| `nkwallet/join` | 89 | 39 | 982.87 | 6,944,100 | `nkwallet.join.ArithCommitNK` | Computed from REPLAY9 |
| `nkwallet/mask` | 11 | 0 | 258.76 | 6,735,236 | `nkwallet.mask.CertLinkNK` | Computed from REPLAY9 |
| `run/expiry6` | 2 | 0 | 3.06 | 2,782,664 | `PoolExpiry6` | Computed from REPLAY9 |
| `run/local` | 4 | 14 | 5.93 | 2,781,516 | `ClientCells` | Computed from REPLAY9 |
| `run/main_cone10` | 39 | 39 | 435.08 | 6,294,468 | `funds11.OrderedHistory` | Computed from REPLAY9 |
| `run/proof` | 19 | 12 | 90.91 | 5,157,816 | `RoundProof` | Computed from REPLAY9 |
| `run/proof10` | 1 | 0 | 5.96 | 5,137,436 | `Transition10` | Computed from REPLAY9 |
| `run/proof3` | 20 | 6 | 74.15 | 4,783,104 | `ClientRows` | Computed from REPLAY9 |
| `run/proof4` | 23 | 11 | 56.11 | 4,789,720 | `ClientResume` | Computed from REPLAY9 |
| `run/proof5` | 27 | 0 | 86.41 | 4,790,616 | `SecretExit` | Computed from REPLAY9 |
| `run/proof6` | 42 | 0 | 209.79 | 6,228,444 | `CommitEquiv` | Computed from REPLAY9 |
| `run/proof8` | 4 | 1 | 8.09 | 4,818,296 | `IsoBase8` | Computed from REPLAY9 |
| `run/proof9` | 1 | 0 | 2.01 | 4,915,920 | `ByteRunEquiv9` | Computed from REPLAY9 |
| **PIN-9 Pool cone subtotal** | **299** | **135 (mixed)** | **2,482.32** | **6,944,100** | `nkwallet.join.ArithCommitNK` | Computed from REPLAY9 |
| 15 purely unchanged packages | 0 | 1,534 | 0.00 | — | Reused read-only | Computed |
| 7 new swap modules (`POOLSWAP.md`) | 7 | 0 | 39.75 | 3,790,612 | `poolswap.PoseidonEquivPool` | Measured in POOLSWAP |
| `AuditPoolSwap.lean` | 1 | 0 | ~2.1 | ~5,922,000 | Audit check | Computed from REPLAY9 |
| **Total compiled** | **307** | **1,669 reused** | **~2,524** | **~6,944,100** | **6.62 GiB peak** | Computed |

At three concurrent capped Lean workers (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `24 GiB` aggregate reservation, matching [REPLAY9.md](REPLAY9.md)), the `~2,524` CPU-seconds of compilation take roughly `14` to `16` minutes elapsed wall time (computed; the slowest single module in the cone is `nkwallet.join.RenderMeasureNK` at `223.66` s). Peak single-module memory stays at `6.62 GiB`, safely inside the 8 GiB worker cap. If the release-point replay also includes `complete9.Complete9`, its closure adds 27 Pool-cone modules (`326` Pool-cone modules out of `2,022` total, REPLAY9 summed wall time `3,071.67` s, same `6.62 GiB` peak RSS).

To reuse the `1,669` unchanged PIN-9 `.olean` objects safely without risking stale-object leakage or modifying the PIN-9 cache, [replay_pool_cone.py](swapgates/replay_pool_cone.py) splits reuse by package purity:

1. Fifteen packages (`1,534` modules: `AspisTree16`, `b3model`, `b3rank`, `nkwallet/arith`, `pin5_base`, `pin9_emit`, `run/arith10`, `run/bal10`, `run/client`, `run/ext10`, `run/join10`, `run/keys12`, `run/pin5_above10`, `run/pin5_below10`, `run/vref10`) contain zero Pool-cone modules. After verifying every module's source SHA-256 against `selection.tsv`, their `lib/` directories are placed read-only on `LEAN_PATH` after `<out>/lib`.
2. Nine packages (`135` unchanged modules mixed with `215` Pool-cone modules: `nkmodel`, `nkrefine`, `nkwallet/join`, `run/local`, `run/main_cone10`, `run/proof`, `run/proof3`, `run/proof4`, `run/proof8`) are never added wholesale to `LEAN_PATH`. Instead, the script populates a fresh `<out>/reuse-lib/` directory containing read-only symlinks exclusively to the `135` digest-verified unchanged `.olean` files.
3. Six all-cone packages (`84` modules: `nkwallet/mask`, `run/expiry6`, `run/proof10`, `run/proof5`, `run/proof6`, `run/proof9`) and `AspisV2Pool` are excluded from reuse altogether, so zero stale `.olean` for any of the `299` Pool-cone modules is visible on `LEAN_PATH`.

The script compiles the `306` modules in strict topological order into `<out>/lib` and finishes by compiling [AuditPoolSwap.lean](swapgates/AuditPoolSwap.lean) and asserting that every printed axiom lies strictly inside the 86-name baseline in [axioms-pin6.tsv](auditfix/axioms-pin6.tsv). The audit checks 13 crate and Poseidon24Ref theorems (`SolmathFields.Correct.permute_correct`, `AspisV2Pool.solmath_fields.Correct.permute_correct`, `V2.PoolSwap.PoseidonEquiv.solmath_permutation_eq_permute24`, `V2.PoolSwap.PoseidonEquivPool.solmath_permutation_eq_permute24`, `V2.PoolSwap.PoolPermute.permute24_pool_crate`, `V2.Funds11.Poseidon24Ref.permute24_pool_spec`, the five `*_pool_match` specifications, `append_one_24_pool_preserves_invariant` and `verifier_afterstate_preserves_invariant`, all standard Lean axioms only) together with all ten `PoolCodeNK` and `Single8Code` headlines (`cross_crate_binding_24_pin8_pool_eq`, `starkFailure_code_le`, `physicalCustody_code`, `PoolCodeRuntimeNK.toPoolRuntimeNK`, `pool8_code`, `native_pool8_general_code`, `spl_pool8_general_code`, `single8_code`, `native_pool8_code`, `spl_pool8_code`). The script has been syntax-checked only (`py_compile`) and has not been run.

## Note for the next pin record: the 12 shifted `Source:` lines in `AspisV2Pool/Funs.lean`

The pinned V2-PIN-7, V2-PIN-8 and V2-PIN-9 Pool translation `AspisV2Pool/Funs.lean` (`25c09b9f14654ad6422a063f819a745f17bdbb1bcbfe38569c3e22592219f8f4`) was emitted and pinned in V2-PIN-7 at commit `e2491527ff2bd20d6066265828b42a69bbd7bba8` (26 December 2026, `docs/v2-128/pin21/pin21-raw-lean.sha256`), when `crates/aspis-statement/src/pool_v1/f5w24_types.rs` had SHA-256 `89246db5faefd40bbdb525327e2abab8f8e29760b6c019618e418bc7475fd812`. In V2-PIN-8, commit `4efec2ce9d1d92031b63925ddecefee11ef8cd4b` (27 December 2026, `docs/v2-128/pin24/overlay.py`) inserted one line (`pub auth_secret: Digest24,`) into the prover-only struct `PairInputNoteWitness24` in `f5w24_types.rs`, changing its SHA-256 to `ee4a48df6b3355ec094c96d701683eac429b084f36d8c1179f23b1e1fc84e0d1`. Because `aspis-pool` compiles `aspis-statement` with `--features pool-v1-kernel` and never references `PairInputNoteWitness24`, neither the Pool ELF (`6e7e3627`) nor any Lean term or type in `AspisV2Pool` changed, so V2-PIN-8 and V2-PIN-9 carried `25c09b9f` forward without re-emitting the Pool. Re-emitting the unmodified V2-PIN-9 tree shifts only six start-and-end `Source:` doc-comment line ranges (12 line numbers, each `+1`) on `decode_lane_sequences` (function, loop 0 and loop body 0, lines 819–828 to 820–829) and `decode_frontier` (function, loop 0 and loop body 0, lines 833–845 to 834–846), giving `a7c06663` with zero change to any Lean declaration or to `AspisV2Pool/Types.lean` (`02421c92`).

## Run totals and where this comes from

Every host build and signed LiteSVM run executed on `BUILD_HOST` inside an individual `systemd-run --user --scope` cgroup (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j2`, zero swaps across all runs; full log in [runs.tsv](swapgates/receipts/runs.tsv)). All scratch build outputs on `BUILD_HOST` were deleted after copying receipts back to the repository.

| Step | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Kind |
|---|---:|---:|---:|---:|---|
| `neg_swap` (199-test negative suite) | 0 | 63.23 | 34,100 | 0 | Measured |
| `probes_pin9` / `probes_swap` (10 lifecycle probes each) | 0 | 0.10 / 0.11 | 24,892 / 24,884 | 0 | Measured |
| `worst_cu_pin9` / `worst_cu_swap` (11 `ASQ2` worst-case runs each) | 0 | 106.26 / 85.76 | 61,848 / 61,988 | 0 | Measured |
| `stack_pin9` / `stack_swap` (6 register-traced deposit/checkpoint cases each) | 0 | 3.43 / 1.16 | 115,460 / 63,668 | 0 | Measured |
| `upgrade_rehearsal` (SOL + SPL in-place upgrade, 42 steps) | 0 | 35.08 | 80,960 | 0 | Measured |
| `cuceil9_swap` / `cuceil9_pin9` (28-case ceiling suite each) | 0 | 197.90 / 214.48 | 64,064 / 63,856 | 0 | Measured |
| `sbf_pool_path` / `sbf_pool_reg` (default CGU SBF builds) | 0 | 59.16 / 78.98 | 655,728 / 655,416 | 0 | Measured |
| `sbf_path_cgu1` / `sbf_reg_cgu1` (`codegen-units = 1` SBF builds) | 0 | 84.28 / 69.25 | 654,304 / 655,236 | 0 | Measured |

Branch `v2-128-swapgates`, directory `docs/v2-128/swapgates`: harness sources (`v2_pin9_cuceil.rs`, `v2_swap_stack_probe.rs`, `v2_swap_upgrade.rs`), vendor check and crates.io switch scripts (`solmath-fields-vendor.sha256`, `check_solmath_vendor.py`, `switch_to_crates_io.py`), Pool-cone replay plan (`replay_pool_cone.py`, `AuditPoolSwap.lean`) and receipts (`receipts/`). Remaining release work is merging the deposit cap/pause change from `v2-128-poolcap`, re-running the combined Pool ELF gates and executing the single release-point Lean cone replay and axiom audit.
