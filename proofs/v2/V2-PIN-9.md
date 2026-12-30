# V2-PIN-9 and remainder reduction on sBPF v3

V2-PIN-9 applies the `mod_both` field-reduction change from [REDBL.md](REDBL.md) on top of [V2-PIN-8](V2-PIN-8.md) and updates the verifier adapter's profile and release bindings to version `v9`. In `crates/aspis-core/src/field/quintic.rs`, both `red_u64` and `red1` become `(x % P_U64) as u32`, which compiles to a single `mod64` instruction on sBPF v3 while keeping `OOD_MAX_ATTEMPTS = 16`, the split nullifier key circuit, the transcript domain tag `v2-f5h-a2t-gaff-b21-q21-nk1`, the payment address version byte `0x04`, the viewing keys `aspisfvk2:` and `aspisivk2:`, and the deployment domain `SHA-256("aspis:v2-pin8:nksplit:deployment-domain:v8")` unchanged. The Pool, Registry and Upload ELFs stay byte-identical to V2-PIN-7 and V2-PIN-8, and the Pool still verifies and settles each staged 65,372-byte proof and 848-byte afterstate in one transaction.

Replacing the shift-and-fold reduction sequence with `(x % P_U64) as u32` shrinks the canonical verifier ELF by 127,624 bytes (from 984,848 to 857,224 bytes) and lowers compute usage across every traced case. On the 28-case traced LiteSVM benchmark from [CUCEIL8](CUCEIL8.md) (`cuceil9.json`), the measured adversarial peak drops to 1,194,118 CU (105,882 CU below 1,300,000), and the analytical unconditional static ELF ceiling drops to 1,225,810 CU under the poset sort bound and 1,226,674 CU under the naive sort bound, both with zero reconciliation error between the simulator trace and the sBPF instruction counts. Payment generation requires no grinding.

## Source changes and bindings

In V2-PIN-8, `red_u64` applied two Mersenne folds `fold_m31(fold_m31(x))` followed by a conditional subtraction of $p = 2^{31} - 1$, and `red1` applied one fold followed by a conditional subtraction. Because $2^{31} \equiv 1 \pmod{p}$, both functions computed $x \bmod p$ on their intended domains, with `red_u64` exact for all `u64` inputs and `red1` exact for all $x < p \cdot 2^{31}$. In V2-PIN-9, `overlay_pin9.py` replaces both bodies with `(x % P_U64) as u32`, which evaluates $x \bmod p$ for every `u64` input in one `mod64` instruction.

The verifier adapter in `programs/r1-cost-probe/src/r1_pool_adapter_w24.rs` and the wallet and relayer constants update only `PROFILE_BINDING` and `RELEASE_BINDING` under the `v9` scheme, isolating V2-PIN-9 deployments from V2-PIN-8 registries while keeping every entry point and check unchanged.

| Binding | Preimage | SHA-256 |
|---|---|---|
| Salted profile | `aspis:v2-pin9:nksplit:f5w24:profile-binding:v9` | `ac1544c2ba5e983b8b993f7e57b62d09f1272d556a2bd293546649c5a76c8a6f` |
| Salted release | `aspis:v2-pin9:nksplit:f5w24:release-binding:v9` | `9b22e0ff6640d87885a71f939eaa5ec0423a3d389f8f8e514ab8d59ced62b6f7` |
| Unsalted profile | `aspis:v2-pin9:nksplit:f5w24:unsalted:profile-binding:v9` | `e4cc0b1ccf2e4460dd51c4b57ccdcac2a5dbf7398bb66d55d251b0973de6b53b` |
| Unsalted release | `aspis:v2-pin9:nksplit:f5w24:unsalted:release-binding:v9` | `0cf50019a976b4ba838d1eead3be63c7c20d61929f27250fd94374c39d176377` |

## Pinned artefacts

I built the canonical and ID-bound verifier ELFs for sBPF v3 using [profile N](ELFSIZE.md) with zero frame diagnostics, and rebuilt the Pool, Registry and Upload ELFs from the same overlay stack to confirm that all three match V2-PIN-7 and V2-PIN-8 byte for byte. Comparing the canonical verifier (`6c2b434b`) with the ID-bound verifier (`6b717434`) shows an exact 64-byte difference at offsets `0xf0..0x12f` (the embedded Pool and verifier program IDs). I also built the optimised prover library, the native CLI wallet and service binaries, and the production browser WebAssembly bundle (`rustc 1.94.1`, `wasm-bindgen 0.2.130`, SIMD128, bulk memory, remapped paths, zero host-path or username leaks).

| Artefact | Bytes | Delta vs V2-PIN-8 | SHA-256 prefix | Notes |
|---|---:|---:|---|---|
| `aspis_pool.so` | 313,712 | 0 | `6e7e3627` | Byte-identical to V2-PIN-7 and V2-PIN-8 (28 frame diagnostics) |
| `aspis_r1_cost_probe_program.so` | 857,224 | -127,624 | `6c2b434b` | Canonical V2-PIN-9 verifier (profile N, 0 frame diagnostics) |
| `aspis_r1_cost_probe_program_idbound.so` | 857,224 | -127,624 | `6b717434` | ID-bound V2-PIN-9 verifier (exact 64-byte diff at `0xf0..0x12f`) |
| `aspis_registry.so` | 179,312 | 0 | `0ff3ed91` | Byte-identical to V2-PIN-7 and V2-PIN-8 (0 frame diagnostics) |
| `aspis_upload.so` | 19,512 | 0 | `cd59a36c` | Byte-identical to V2-PIN-7 and V2-PIN-8 (0 frame diagnostics) |
| `libaspis_r1_cost_probe.rlib` | 6,915,974 | — | `61f004e6` | Release prover library |
| `cli_wallet_v2` | 3,895,288 | — | `f8c86947` | Release CLI wallet |
| `relayer_v2` | 2,414,072 | — | `51148121` | Release relayer service |
| `v2_browser_wallet_bg.wasm` | 2,305,599 | -102,853 | `e53e83b8` | Production WASM, SRI `sha256-5T6DuFNRK1nFaF2X22n04ZJ32EVxsTEgvOofSOBToLM=` |

Full digests for all binaries, including `setup_v2`, `keeper_v2` and `cosigner_v2`, live in [pin9-elf.tsv](pin9/receipts/pin9-elf.tsv), [prover.sha256](pin9/receipts/prover.sha256), [native-bins.tsv](pin9/receipts/native-bins.tsv) and [wasm-prod.tsv](pin9/receipts/wasm-prod.tsv).

## Compute ceiling and signed LiteSVM measurements

I ran the full 28-case traced CUCEIL8 benchmark (`cuceil9.json`) and static ELF control-flow analysis (`summary.json`, `counts.tsv`) on the pinned V2-PIN-9 verifier (`6c2b434b`) and Pool (`6e7e3627`). Every case reconciled with zero instruction or CU discrepancy and passed strict verification under 1,299,999 CU (`all_strict_pass = true`). The verifier `.text` section holds 102,100 sBPF instructions with 2,127 static `mod64` (`0x97`) instructions, and the adversarial peak trace executes 14,994 dynamic `mod64` instructions.

| Quantity | Kind | CU | Margin below 1,300,000 |
|---|---|---:|---:|
| Adversarial peak (`adv_241_wc_max_c2700_pref1_rol_d18_coll`) | Measured | 1,194,118 | 105,882 |
| Verifier CPI portion on peak (940,235 insns + SHA syscalls) | Measured | 1,124,188 | — |
| Pool and CPI overhead on peak | Measured | 69,930 | — |
| Ceiling without rare events (poset sort) | Analytical | 1,206,118 | 93,882 |
| Ceiling with 8 query blocks (poset sort) | Analytical | 1,213,406 | 86,594 |
| Unconditional static ELF ceiling (poset sort, 45 OOD retries) | Analytical | 1,225,810 | 74,190 |
| Unconditional static ELF ceiling (naive sort, 45 OOD retries) | Analytical | 1,226,674 | 73,326 |

On the signed negative suite ([negative.json](pin9/receipts/negative.json)), all 199 tests passed: 177 single-check rejections failed with protected state unchanged and 22 positive controls succeeded. All `v2-browser-wallet` and `relayer_v2` unit tests and the Node.js production WASM checks (`test_wasm_node.mjs`) passed. In the live LiteSVM CLI wallet and relayer lifecycle ([wallet9-litesvm.json](pin9/receipts/wallet9-litesvm.json)), Alice transferred 100 units with fee 37 to Bob at 1,160,023 CU (`overlapped_prepare = true`, `local_update = true`), transferred 80 units with fee 37 to her FVK-issued address at 1,167,638 CU, and Bob withdrew 40 units with fee 37 at 1,160,696 CU; the watch-only FVK wallet recovered all four notes and tracked both spends via recomputed nullifiers (`226` unspent, `2` spent), matching Alice's spending wallet, while both mnemonic and Solflare-plus-password restores reproduced identical addresses and balances.

## Charon and Aeneas translations

I re-emitted the three changed Rust crates (`AspisV2`, `AspisV2Prover` and `AspisV2Client`) using strict Charon 0.1.315, Aeneas `0d21a9ec`, Rust nightly 2026-09-17 and Lean 4.36.0-rc2 via [stage_pin9.py](pin9/stage_pin9.py) and [emit_pin9.sh](pin9/emit_pin9.sh), with zero `sorry`, `axiom` or `opaque` declarations and zero errors. All four `AspisV2Pool` files remain byte-identical to V2-PIN-7 and V2-PIN-8, and every external template file (`TypesExternal_Template.lean` and `FunsExternal_Template.lean`) stays byte-identical to V2-PIN-8, introducing zero new external symbols or axioms.

| Namespace | V2-PIN-8 `Funs.lean` | V2-PIN-9 `Funs.lean` | V2-PIN-9 `Types.lean` | Charon functions |
|---|---|---|---|---:|
| `AspisV2Pool` | `25c09b9f` | `25c09b9f` | `02421c92` | 772 |
| `AspisV2` (verifier) | `a99cc563` | `3d002b03` | `dbb9bdea` | 1,557 |
| `AspisV2Prover` | `4c82b27d` | `1e91640d` | `bb42c54b` | 1,009 |
| `AspisV2Client` | `d9787e0d` | `86239948` | `e5f8709f` | 1,168 |

Full LLBC digests (raw and path-normalised), raw Lean file digests and per-step emission metrics are recorded in [pin9-llbc.tsv](pin9/pin9-llbc.tsv), [pin9-raw-lean.sha256](pin9/pin9-raw-lean.sha256) and [emission.tsv](pin9/receipts/emission.tsv).

## Lean proof ports and focused verification

Replacing `red_u64` and `red1` with `(x % P_U64) as u32` changes their Lean definitions in `AspisV2`, `AspisV2Prover` and `AspisV2Client`. Because `red_u64` was already exact for every `u64` input, the V2-PIN-9 and V2-PIN-5/7/8 `red_u64` functions remain equal unconditionally (`eq_pin9_red_u64`), which we proved by `funext` modular arithmetic in [Pin9VerifierArith.lean](nkrefine/Pin9VerifierArith.lean) and [Pin9ProverArith.lean](nkwallet/arith/Pin9ProverArith.lean). Because `red1` previously agreed with $x \bmod p$ only for $x < p \cdot 2^{31}$, `red1_eq_of_lt` establishes equality for every $x < p \cdot 2^{31}$, and we proved unconditional equalities for callers whose internal sums stay below that bound (`Quintic.mul`, `Quintic.mul_add`, `Quintic.square`, `Prepared.new`, `Prepared.mul`, `Prepared.mul_add`, `Decic.mul`, `Decic.mul_add`, `pack_base4`, `frob_apply`, `inv_f`, `ext_col_vals_f`, `external_linear_lazy_24_f`, `eval_double_24_f`, `eval_quad_24_f`, `finish_relation_round_g`, `add_value_lanes_24`, `cube_sum_f`, `round_poly_gf`, `round_poly_gg`, `fold_f_to_g_dual` and `fold_g`). For callers whose `red1` or `mul_m31` inputs depend on arguments (`Quintic.mul_m31`, `Decic.mul_m31`, `projected_f5`, `line_sums_half_g_loop0`, `evaluate_pair_with_selectors_24_loop1`, `evaluate_pair_with_selectors_24_loop2_loop2`), we proved canonical-input and loop-bound refinement lemmas in [Pin9VerifierArith.lean](nkrefine/Pin9VerifierArith.lean), [Pin9VerifierLoops.lean](nkrefine/Pin9VerifierLoops.lean), [Pin9VerifierScan.lean](nkrefine/Pin9VerifierScan.lean) and their prover mirrors [Pin9ProverArith.lean](nkwallet/arith/Pin9ProverArith.lean), [Pin9ProverLoops.lean](nkwallet/arith/Pin9ProverLoops.lean) and [Pin9ProverScan.lean](nkwallet/arith/Pin9ProverScan.lean).

I ported [VerifierLeafNK.lean](nkrefine/VerifierLeafNK.lean), [VerifierBlocksNK.lean](nkrefine/VerifierBlocksNK.lean) (updating the salted `v9` binding bytes), [VerifierCopyNK.lean](nkrefine/VerifierCopyNK.lean), [ExplicitVerifierNK.lean](nkrefine/ExplicitVerifierNK.lean), [ProverLeafNK.lean](nkwallet/arith/ProverLeafNK.lean), [ProverBlocksNK.lean](nkwallet/arith/ProverBlocksNK.lean), [ProverCopyNK.lean](nkwallet/arith/ProverCopyNK.lean), [PointWeightsProverNK.lean](nkwallet/arith/PointWeightsProverNK.lean), [QuinticArithNK.lean](nkwallet/join/QuinticArithNK.lean) and [ArithTerminalNK.lean](nkwallet/join/ArithTerminalNK.lean). Using focused single-file `lake env lean` compiles in capped scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-j1`) against a fresh PIN-9 object directory with zero V2-PIN-8 `.olean` files on `LEAN_PATH`, 37 modules passed with exit status 0, zero swaps, peak RSS 6,085,408 KiB and total wall time 581.24 s ([lean-pin9-runs.tsv](pin9/receipts/lean-pin9-runs.tsv)). The entire `nkrefine/` verifier chain passes unchanged in statement through [VerifierNK.lean](nkrefine/VerifierNK.lean) (`emitted_accepts_nk`, `verifier_pin8_accepts_implies_acceptsNK`, `verifier_pin8_extracts_nk`), and `ProverParityNK`, `ClientParityNK`, `WorkerParityNK`, `ProverLeafNK`, `ProverBaseNK`, `QuinticArithNK`, `SelectorsActiveProverNK`, `ProverBlocksNK` and `ProverCopyNK` all pass on the PIN-9 prover and client translations. Across all 241 printed `#print axioms` checks ([lean-pin9-axioms.tsv](pin9/receipts/lean-pin9-axioms.tsv)), every newly added theorem uses only `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler` references appear, and all 10 observed axiom names lie strictly inside the 86-name V2-PIN-8 baseline (zero axioms added or removed).

## Run totals

Every heavy build, test, emission and Lean command ran on `BUILD_HOST` inside an individual `systemd-run --user --scope` cgroup with `MemoryHigh=6G`, `MemoryMax=8G` and `MemorySwapMax=0`, in release mode, with zero swaps across all 76 invocations.

| Group | Commands | Exit | Wall seconds | Peak RSS in KiB | Swaps |
|---|---:|---:|---:|---:|---:|
| [ELFs, prover, CLI, WASM, CUCEIL9, negatives and LiteSVM wallet](pin9/receipts/runs.tsv) | 18 | 0 | 955.95 | 655,220 | 0 |
| [Charon, Aeneas and standalone Lean checks](pin9/receipts/emission.tsv) | 21 | 0 | 1,566.73 | 4,656,988 | 0 |
| [Focused PIN-9 Lean module compiles](pin9/receipts/lean-pin9-runs.tsv) | 37 | 0 | 581.24 | 6,085,408 | 0 |

## Full clean-room replay and remaining security scope

Following the focused verification above, I added canonical-input wrappers in [Pin9ProverCanon.lean](nkwallet/arith/Pin9ProverCanon.lean), [Pin9ProverHelpersA.lean](nkwallet/arith/Pin9ProverHelpersA.lean), [Pin9ProverHelpersB.lean](nkwallet/arith/Pin9ProverHelpersB.lean) and [Pin9ProverHelpers.lean](nkwallet/arith/Pin9ProverHelpers.lean) for all 11 remaining prover-only `mul_m31` helpers, ported their eight callers plus `ArithReplayNK`, `ArithTerminalNK`, `complete9.RevSemanticNK9` and `complete9.TopReverseNK9`, and ran an unbroken clean-room full V2-PIN-9 replay of all 3,251 modules and four standalone audit modules in [REPLAY9.md](REPLAY9.md) (exit 0, 6,958.47 s combined elapsed wall time, peak RSS 7,155,684 KiB, zero swaps, all 236 audited declarations strictly within the 86-name axiom baseline). The security obligations outside the Lean replay remain those listed in [CLOSEOUT8.md](CLOSEOUT8.md#remaining-obligations) and [TRUST-V2.md](TRUST-V2.md).

## Reproduction

Run `bash docs/v2-128/pin_check9.sh .` at the repository root to reconstruct the full V2-PIN-9 source tree from commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` through the R12, R13, R14, PIN-7, R15, PIN-8 and [overlay_pin9.py](pin9/overlay_pin9.py) overlays, verify all 39 modified file digests against [pin9-sources.sha256](pin9/pin9-sources.sha256), check the split-key schedule, four numerical ranks and arithmetic bounds with [check_pin8.py](pin24/check_pin8.py), and validate all committed build, CUCEIL9, negative, wallet, emission and Lean receipts. Pass `--elf-dir DIR`, `--emission-dir DIR` and `--wasm-dir DIR` to compare compiled binaries and raw Lean emissions.
