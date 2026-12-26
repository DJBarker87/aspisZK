# Faithful core externals, eliminated cross-type parametricity, and `E.Coupling` status

I eliminated both `BitReversalTotal` and `CrossTypeParametricity` from `V2.Coupling.Fifteen.clientSeven` ([CLIENTPROOF7](CLIENTPROOF7.md)) on [PIN-5](V2-PIN-5.md), restated the client-to-model comparison as `V2.Coupling.Fifteen.clientEight`, reduced its `#print axioms` footprint from 39 to 36, and built the constructible components of `V2.Compose.Experiment.Coupling` together with rank-guard, attempt-refinement, and rollback-budget bridges from the [remaining coupling obligations](COUPLING15.md#outstanding-work). Following the [shared-externals recipe](JOINT.md), the script [`externals8.py`](clientproof8/externals8.py) edits only the three hand-supplied `FunsExternal.lean` files while keeping all six Aeneas-generated `Types.lean` and `Funs.lean` files byte-identical to PIN-5 and PIN-5R5.

## Before and after statements

Both `clientSeven` and `clientEight` bound the statistical distance between the split browser-worker client execution and the ideal simulation by `620901 / 10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi)`. In `clientSeven` ([`comparison7.py`](clientproof7/comparison7.py)), the theorem took five structured premises alongside `io : Store.DurableStorage`:

```lean
theorem V2.Coupling.Fifteen.clientSeven
    (honest : ClientProof.HonestInputPrecondition pay args r)
    (param : ClientProof.Iso7.CrossTypeParametricity)
    (alloc : ClientProof.HonestDeviceAllocations w lo hi)
    (published : ∀ x z, ClientProof.DurablePublicationContract (H x z) mode supply (cb x z))
    (reversals : ClientProof.BitReversalTotal) :
    Close ... (620901/10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi))
```

In `clientEight` ([`comparison8.py`](clientproof8/comparison8.py)), the theorem takes three structured premises alongside `io : Store.DurableStorage`:

```lean
theorem V2.Coupling.Fifteen.clientEight
    (honest : ClientProof.HonestInputPrecondition pay args r)
    (alloc : ClientProof.HonestDeviceAllocations8 w lo hi)
    (published : ∀ x z, ClientProof.DurablePublicationContract (H x z) mode supply (cb x z)) :
    Close ... (620901/10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi))
```

| Hypothesis in `clientSeven` | Disposition in `clientEight` | Evidence or reason |
|---|---|---|
| `reversals : BitReversalTotal` | Eliminated (proved) | Defined `U8.reverse_bits` and `U32.reverse_bits` at the bit level in `AspisV2Prover/FunsExternal.lean` and proved `bitReversalTotal_proved` and `requiredCalls_proved` with zero external axioms in [`BitReversalCore8.lean`](clientproof8/BitReversalCore8.lean) and [`BitReversal8.lean`](clientproof8/BitReversal8.lean). |
| `param : CrossTypeParametricity` | Deleted | Defined `core.result.Result.is_err` by pattern matching in `AspisV2/FunsExternal.lean` (`rel_result_is_err` proved with zero external axioms in [`IsoBase8.lean`](clientproof8/IsoBase8.lean)); moved `alloc.vec.Vec.try_reserve_exact` at its two crate-local element types into `HonestDeviceAllocations8` (`TryReserveAllocations`). |
| `alloc : HonestDeviceAllocations w lo hi` | Extended to `HonestDeviceAllocations8 w lo hi` | Retains the three constructor allocations and adds `try_reserve : TryReserveAllocations` for `Point<M31>` and `PoolV1PairCopyRowLinkV1` per the 19 December 2026 allocation policy ([`HonestPremises8.lean`](clientproof8/HonestPremises8.lean)). |
| `honest : HonestInputPrecondition pay args r` | Retained | Re-verified in the Lean kernel on the real PIN-5 withdrawal witness `step3_withdrawal_C1_to_C2` (`RealWithdrawalWitness8`, zero external axioms). |
| `io : Store.DurableStorage` and `published : DurablePublicationContract` | Retained | Durable reservation log and worker callback publication contract from [CLIENTPROOF2](CLIENTPROOF2.md#durable-reservations-and-callbacks). |

## Faithful core externals and deletion of `CrossTypeParametricity`

The three standard-library functions `core::result::Result::is_err`, `core::num::u8::reverse_bits`, and `core::num::u32::reverse_bits` are pure total functions in Rust `core` that previously stood as opaque axioms in `AspisV2/FunsExternal.lean` and `AspisV2Prover/FunsExternal.lean`. The script [`externals8.py`](clientproof8/externals8.py) builds fresh `ext8` and `client` source trees from `PIN5_BASE/src` and `docs/v2-128/xclient/raw/AspisV2Client`, replacing only those three declarations in the hand-supplied `FunsExternal.lean` files while forwarding `AspisV2Client/FunsExternal.lean` to the unified `_root_.*` definitions.

| File | SHA-256 in `clientproof8` | Relation to PIN-5 / PIN-5R5 |
|---|---|---|
| `AspisV2/Types.lean` | `7db8c82121895934b7d630f577accd18ff6ee42b09f02d13e2b0e7b67c39fb61` | Byte-identical to PIN-5 |
| `AspisV2/Funs.lean` | `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d` | Byte-identical to PIN-5 |
| `AspisV2/FunsExternal.lean` | `f1124c9b7135c43a82f2a8c224f4484e443ac418477c9b9a2dcf04489974404f` | Replaces opaque `Result.is_err` with pattern match |
| `AspisV2Prover/Types.lean` | `00040b7f2cbe7e177edb67e1c04bb3f0179045e17b1316f69f7e999b8d465d38` | Byte-identical to PIN-5 |
| `AspisV2Prover/Funs.lean` | `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8` | Byte-identical to PIN-5 |
| `AspisV2Prover/FunsExternal.lean` | `52c5934b75875225c0667356b774b165c5ca5af286b09484975b878eaca40436` | Replaces opaque `U8.reverse_bits` and `U32.reverse_bits` with bit-level `reverseBitsBv` |
| `AspisV2Client/Types.lean` | `c599b5061106b7cd2c9ec1fa0d602473de41b4ca05a14ada4be31acc9126e7d0` | Byte-identical to PIN-5R5 |
| `AspisV2Client/Funs.lean` | `dd53cea737fcbf5d69d37506cb7166d2fb2ab2134fe8bfe9b5cf02dce7a83d6c` | Byte-identical to PIN-5R5 |
| `AspisV2Client/FunsExternal.lean` | `9e8cf7a37d8209bc9d0f3cb0e4d1983be2293d178f7714f76ad42b44be71e421` | Forwards `Result.is_err` and `reverse_bits` to `_root_.*` |

In `AspisV2/FunsExternal.lean`, `core.result.Result.is_err` pattern-matches `Ok _` to `ok false` and `Err _` to `ok true`. Because this definition inspects only the outer constructor, [`IsoBase8.lean`](clientproof8/IsoBase8.lean) proves `rel_result_is_err` for any pair of payload relations by cases on `Result` with zero external axioms, removing `is_err` from `CrossTypeParametricity`.

In `AspisV2Prover/FunsExternal.lean`, `core.num.U8.reverse_bits` and `core.num.U32.reverse_bits` are defined by `BitVec.ofFn (fun i => x.getLsbD (w - 1 - i.val))` wrapped in `Result.ok`. In [`BitReversalCore8.lean`](clientproof8/BitReversalCore8.lean) and [`BitReversal8.lean`](clientproof8/BitReversal8.lean), I proved that `reverseBitsBv` is an involution on every width (`reverseBitsBv_involutive`), specialised it to `u8_reverse_bits_involutive`, `u32_reverse_bits_involutive`, and all prover ranges (`0 ≤ k < 256` for `u8`, `0 ≤ j < 1024`, `0 ≤ 1024 * i < 2^21` for `i < 2048`, and `0 ≤ q < 2^21` for `u32`), proved exact numerical agreement with the prover refinement's `bitRev8` and `bitRev32` (`u8_reverse_bits_eq_rev`, `u32_reverse_bits_eq_rev`), and discharged `BitReversalTotal` (`bitReversalTotal_proved`) and `Workspace.requiredCalls` (`requiredCalls_proved`) with zero external axioms.

With `Result.is_err` proved, the only remaining item from `CrossTypeParametricity` was `alloc.vec.Vec.try_reserve_exact`, which is an allocation operation. Following the 19 December 2026 allocation policy, I moved it into `V2.ClientProof.HonestDeviceAllocations8` as `try_reserve : TryReserveAllocations` ([`HonestPremises8.lean`](clientproof8/HonestPremises8.lean)) and deleted `CrossTypeParametricity` completely. `TryReserveAllocations` names the exact two distinct crate-local element types and reserve sizes used in the client-prover isomorphism:

1. `Point<M31>` (`8` bytes per element, 4-byte alignment) in `build_domain_xy`: reserving `n ∈ {256, 1024}` elements on an empty vector (`2,048` bytes or `8,192` bytes) preserves empty capacity without modifying the vector contents.
2. `PoolV1PairCopyRowLinkV1` (`8` bytes per element, 2-byte alignment) in `build_pool_v1_pair_forest_copy_row_schedule_v1`: reserving `72` additional elements (`576` bytes; at runtime `64 + 72 = 136` elements, `1,088` bytes) on any vector of length `≤ 127` succeeds without modifying the existing elements.

Because the relational engine ([`gen_iso8.py`](clientproof8/gen_iso8.py)) tracks `v.val` equality across the client and prover translations, `try_reserve` discharges both `rel_try_reserve_point_m31` and `rel_try_reserve_copy_row_link` in [`IsoBase8.lean`](clientproof8/IsoBase8.lean), re-proving all 1,671 relational theorems in `IsoEngine8`, `IsoBatch8a`, `IsoBatch8b`, and `MonoIso8`.

## Status of `V2.Compose.Experiment.Coupling`

In [`compose/Experiment.lean`](compose/Experiment.lean), `E.Coupling` has four fields: `honest`, `model`, `marginal`, and `asks`. In [`Coupling8.lean`](clientproof8/Coupling8.lean), I constructed Fields 1, 2, and 4 directly in the `compose.Experiment` environment with zero axioms beyond Lean's three logical axioms and the four Solana runtime types already carried by `Experiment` (`solana_pubkey.Pubkey`, `alloc.rc.Rc`, `core.cell.Ref`, `core.cell.RefCell`):

- `honestOfWitness` constructs Field 1 (`∀ x, Live.HonestData (E.plan x).family`) from valid B3 payment traces using `Wire.Joint.realArith` and `Helper3.rustActOf`.
- `modelOfWitness` constructs all four subfields of Field 2 (`Live.RunningModellingPremises`: `keysUniform`, `seedLaw`, `seedEntropy`, and `rustMasked`) from valid normalised B3 witnesses.
- `asksOfSublist` constructs Field 4 (`∀ s, (E.out s).1.Sublist (E.trace s)`) for any recorded-wallet experiment whose observation extracts a sublist of `E.trace s`.
- `couplingOfMarginalAsks` and `privacyOfMarginalAsks` assemble `E.Coupling` and derive `E.privacy` (`Close E.observed E.simulated privacyLimit`, with `privacyLimit < dy 130`) once `marginal` and `asks` are supplied.

Field 3 (`marginal : (E.law.map fun s => (s.2.1, E.out s)) = Live.runningCampaign ...`) cannot yet be instantiated directly from `V2.Coupling.Fifteen.clientEight` for the real wallet because of five concrete obstructions:

1. **Duplicate-declaration environment collision between `B12*` and `Priv3.Priv.P11.*`.** In `coupling12` and `coupling15`, the balanced rank-guard hierarchy (`bal8`) clones 86 `Priv3.*` modules as `B12*.lean` while keeping identical Lean declaration names (such as `V2.ZK3.Campaign.Seeded.Online.treeKey.match_1`). Because `compose/Experiment.lean` and `compose/Live.lean` import `Priv3.RunningPrivacy` (`Priv3.Priv.P11.*`) whereas `clientEight` imports `Bound15` (`B12P11*`), Lean rejects importing both into one module until `compose/Live.lean` is ported onto the balanced hierarchy.
2. **Pre-balanced versus balanced rank-guard model.** `Live.runningCampaign` and `Live.simCampaign` in `compose/Live.lean` still run the pre-balanced `StrictRank.check`, whereas `clientEight` targets the balanced `StrictRank.check12` from `Guard12`.
3. **Exact distribution equality versus statistical distance.** `E.Coupling.marginal` requires exact PMF equality `=`, whereas `clientEight` (via `coupling15`) yields `Close ... (620901 / 10^45 + 1 / 2^211 + discrepancy ...)`, which incurs an explicit `1 / 2^211` attempt-seed collision loss (`Seed.lean`) alongside the `discrepancy` term. Either `Experiment.privacy` must accept a `Close` marginal with additive loss, or the attempt-seed collision must be folded inside `runningCampaign`.
4. **Unclosed `discrepancy` term.** `clientEight` leaves `discrepancy e keys D pay valid client extra rust lo hi` unproved, because the remaining single-attempt prover-to-model equations in [COUPLING15](COUPLING15.md#outstanding-work) are not yet all closed.
5. **Lazy `byteRun` versus finite `Deferred.Table`.** `Experiment.trace` samples from `Words Q` via lazy `byteRun`, whereas `clientEight` runs `Fourteen.Adaptive.oracle` on the finite pre-sampled `Deferred.Table (S x)`; closing `marginal` requires equating the recorded-wallet observation under `byteRun` with the adaptive deferred table.

## Progress on the `COUPLING15` obligations

I addressed the four `COUPLING15.md` obligations in order across [`Obligations8.lean`](clientproof8/Obligations8.lean) and [`Rollback8.lean`](clientproof8/Rollback8.lean):

1. **Identifying model draws and rank guards.** In [`Obligations8.lean`](clientproof8/Obligations8.lean), I proved `columns_passes_iff_freeColTraceRank` and `rank12_iff_columns_passes` unconditionally with zero external axioms, establishing that `StrictRank.rank12` (`Guard12`) coincides exactly with `Columns.passes` (`∀ col : Fin 27, freeColTraceRank p col = fullBalancedTraceRank p`). From that equivalence and `u32ReverseBitsExactSpec_proved`, I proved both rank-guard clauses of `Decision15.arithmetic` unconditionally with zero external axioms: `hiding_rank_f5_matches_joint` (`f5w24_rank.hiding_rank_f5` agrees with `StrictRank.basis ∧ StrictRank.four`) and `trace_guard_w24_matches_rank12` (`f5w24_rank.trace_guard_w24` accepts iff `StrictRank.rank12` holds and rejects with `verifier.Error.Rejected` otherwise). Identifying the remaining Rust draw addresses (salt root, noise draws, helper-column draws, and challenge draws) with the model table entries in `Decision15` remains open.
2. **Opening and certificate equations.** In [`Obligations8.lean`](clientproof8/Obligations8.lean), I proved `resultIsErrSpec_proved`, `u8ReverseBitsExactSpec_proved`, and `u32ReverseBitsExactSpec_proved` unconditionally with zero external axioms and specialised `AttemptComposeRefine.prove_f5w24_attempt_refines_wire` to `prove_f5w24_attempt_refines_wire8`, reducing the external standard-library contract bundle from 13 to 10. Proving that the emitted opening bytes, Merkle paths, and sumcheck certificate bytes equal the exact ideal wire bytes inside `discrepancy` remains open.
3. **Runtime reads and rollback.** In [`Rollback8.lean`](clientproof8/Rollback8.lean), I proved `runtime_reads_within_rMax` (zero external axioms) and `replayRows_within_rMax`, combining `V2.Coupling.Fifteen.Pool.replayRows` (`≤ 1,373 * m` shared oracle reads across `m ≤ 2^20` committed spends and rolled-back invocations) with any consistent external trace of length `Q_ext ≤ 2^96 + (2^28 - 4) * 2^20` to stay within `Coupling.Twelve.rMax = 2^96 + 1,369 * 2^20 + 2^28 * 2^20` while preserving `FundsW24` and oracle consistency. Connecting the runtime journal directly into the `Experiment.trace` marginal law remains open.
4. **Concrete hash step.** Proving that the Aeneas-translated SHA-256 compression function matches the oracle contract `SHA` / `SingleOracle` (removing the `speed_kernels.sha256_fast.sha256` and `solana_sha256_hasher.hashv` axioms) remains open.

## Remaining obligations

`V2.Coupling.Fifteen.clientEight` removes `BitReversalTotal` and `CrossTypeParametricity` and lowers the axiom count to 36, while remaining conditional on `HonestInputPrecondition`, `HonestDeviceAllocations8`, `Store.DurableStorage`, and `DurablePublicationContract`, with no bound proved on `discrepancy`. Establishing `E.Coupling` for the real wallet requires porting `compose/Live.lean` onto the balanced `B12` rank-guard hierarchy (resolving the `B12P11*`/`Priv3.Priv.P11.*` collision), handling the `1 / 2^211` seed-collision loss in `Experiment.privacy`, closing the remaining draw-identification, opening/certificate, and concrete SHA-256 obligations in `discrepancy`, equating lazy `byteRun` with the adaptive deferred oracle, and linking the Aeneas translations to the compiled binaries. This milestone adds no compute-unit measurement and does not establish the overall objective of more than 128 bits of classical security without grinding within 1,300,000 CU for verification and settlement including pool operations in one transaction after proof staging.

## Measurements, axiom audit and reproduction

I started from commit `8047648b435` on branch `v2-128-clientproof8`, verified all 38 checks in `pin_check5.sh` (PIN-5), and kept all experimental work inside `docs/v2-128` as reproducible Python overlays on base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`.

Because `ext8` replaces three opaque declarations in `AspisV2/FunsExternal.lean` and `AspisV2Prover/FunsExternal.lean`, I rebuilt the entire dependent PIN-5 cone in fresh per-package object directories on `BUILD_HOST` under `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with no mixed pins (`pin5_cone8`: 572 modules, `vref8`: 268 modules, `main_cone8`: 58 modules, `bal8`: 102 modules, `join8`: 64 modules; 1,064 cone `.olean` files built via [`cone_build.py`](clientproof8/cone_build.py)), and then compiled all [223 recorded targets](clientproof8/runs.tsv) (`ext8`, `client`, `local`, `proof`, `proof3`, `proof4`, `proof5`, `proof6`, and `proof8`) at source revision `c1e8737d9b837b11173f4301c30ad3d039b35f06`. Measured summed wall time across the 223 recorded targets was 933.86 seconds (129.63 seconds for the 8 `ext8` targets and 175.32 seconds for the 16 `proof8` targets), peak process RSS was 6,255,112 KiB overall (`proof6/CommitEquiv`) and 5,601,000 KiB within `proof8` (`proof8/RealWithdrawalWitness8`), every target exited with status 0, and swap count was 0 throughout.

| Target | Exit | Wall seconds | Peak RSS in KiB | Swaps |
|---|---:|---:|---:|---:|
| `ext8/AspisV2/FunsExternal` | 0 | 1.00 | 1,524,804 | 0 |
| `ext8/AspisV2/Funs` | 0 | 67.61 | 4,277,224 | 0 |
| `ext8/AspisV2Prover/FunsExternal` | 0 | 0.92 | 1,517,460 | 0 |
| `ext8/AspisV2Prover/Funs` | 0 | 53.22 | 3,518,104 | 0 |
| `client/AspisV2Client/FunsExternal` | 0 | 0.91 | 1,522,792 | 0 |
| `client/AspisV2Client/Funs` | 0 | 62.45 | 3,843,664 | 0 |
| `proof8/BitReversalCore8` | 0 | 1.74 | 4,206,572 | 0 |
| `proof8/SecretPair7` | 0 | 1.66 | 4,806,084 | 0 |
| `proof8/BitReversal8` | 0 | 1.63 | 4,793,276 | 0 |
| `proof8/HonestPremises8` | 0 | 1.60 | 4,797,600 | 0 |
| `proof8/IsoBase8` | 0 | 2.22 | 4,841,248 | 0 |
| `proof8/IsoEngine8` | 0 | 6.04 | 4,987,628 | 0 |
| `proof8/IsoBatch8a` | 0 | 5.41 | 5,011,076 | 0 |
| `proof8/IsoBatch8b` | 0 | 15.86 | 5,375,908 | 0 |
| `proof8/MonoIso8` | 0 | 2.36 | 4,887,460 | 0 |
| `proof8/ClientEightBound15` | 0 | 3.34 | 4,944,152 | 0 |
| `proof8/Rollback8` | 0 | 1.58 | 4,728,648 | 0 |
| `proof8/RealWithdrawalWitness8` | 0 | 124.68 | 5,601,000 | 0 |
| `proof8/Coupling8` | 0 | 1.74 | 4,917,660 | 0 |
| `proof8/Obligations8` | 0 | 2.14 | 4,843,544 | 0 |
| `proof8/AuditClientEight` | 0 | 1.69 | 4,911,568 | 0 |
| `proof8/AuditComposeEight` | 0 | 1.63 | 5,029,620 | 0 |

The two audit modules `AuditClientEight` and `AuditComposeEight` checked [78 public theorem `#print axioms` reports](clientproof8/axioms.tsv) with zero warnings, zero errors, zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `Lean.trustCompiler`. Forty-nine of those 78 theorems depend only on `Classical.choice`, `Quot.sound`, and `propext`, including `bitReversalTotal_proved`, `reverse_bits_involutive_on_used_ranges`, `result_is_err_eq`, `rel_result_is_err`, `rel_u8_reverse_bits`, `rel_u32_reverse_bits`, `realWithdrawal_honestInput`, `runtime_reads_within_rMax`, `rank12_iff_columns_passes`, `hiding_rank_f5_matches_joint`, and `trace_guard_w24_matches_rank12`.

The headline theorem `V2.Coupling.Fifteen.clientEight` depends on **36** axioms, down from **39** in `V2.Coupling.Fifteen.clientSeven` (verified by [`audit.py`](clientproof8/audit.py)). The three eliminated axioms are `core.num.U32.reverse_bits`, `core.num.U8.reverse_bits`, and `core.result.Result.is_err`. The 36 remaining axioms consist of Lean's 3 logical axioms (`Classical.choice`, `Quot.sound`, `propext`), 32 shared `_root_.*` external declarations, and 1 client-only mode-selector enum (`AspisV2Client.f5w24_prover.wallet_driver.Selected`).

I regenerated all 223 source files from scratch in an empty directory on `BUILD_HOST` using [`check.sh`](clientproof8/check.sh) (`--check`) and confirmed that every recorded SHA-256 hash matches. To reproduce the source check, set `PIN5_BASE` and run `bash "$V2/clientproof8/check.sh" --check` from an empty directory with `V2` pointing to `docs/v2-128`. For full compilation and axiom verification against `axioms.tsv`, use an empty directory, set `PIN5_BASE`, `MAIN`, `VREF`, `COUPLING15`, `LEAN_BIN_DIR`, `BCHLINK_LIB`, and `AENEAS_LEAN`, and omit `--check`.

## Errata from REFEREE-CLIENTPROOF8 (added with CP10FIX)

[`REFEREE-CLIENTPROOF8.md`](REFEREE-CLIENTPROOF8.md) listed five fixes. `clientproof8/` is a frozen record superseded by [CLIENTPROOF10](CLIENTPROOF10.md); its receipts are not regenerated. The wording corrections below restate what the referee read in the sources, and the status of each fix is given in [CP10FIX.md](CP10FIX.md).

- **`Coupling8` construction (referee fix 3).** `honestOfWitness` fills `Trial.Family` with the zero function (unused by `witness8Of` and `instantiate`). `hnorm` must already hold on `coeffWitness (valid x j).1`. `modelOfWitness` and `asksOfSublist` discharge `RunningModellingPremises` and `asks` by definition over `Experiment.law` and the caller-supplied `hsub`. The whole Rust-to-model correspondence therefore sits inside the `marginal` premise.
- **Premises of `prove_f5w24_attempt_refines_wire8` (referee fix 4).** Besides the ten remaining standard-library contracts, the theorem takes `SingleOracle` (`O = sha256Real`), `TerminalF5W24Spec`, `hmat_run`, `hseq`, `hd_ok`, `hh1_ok`, `hh2_ok`, `htr_ref`, `hsum_zero` (`SumAt`) and `hrep` (`ReplayAt`). `AttemptWireOk` matches the prover's own computed buffers, not `Wire.encode`.
- **Rank-guard bridges and the budget (referee fix 5).** `hiding_rank_f5_matches_joint` and `trace_guard_w24_matches_rank12` target `Priv3`-named modules. Using them in `Decision15.arithmetic` needs `compose`/`RankGuardsRefine` ported onto `B12*` and the coordinate and table-address equalities supplied. `runtime_reads_within_rMax` lowers the allowed `Q_ext` by `4 * nMax = 2^22` to absorb `1,373` versus `1,369` reads per attempt (`Q_ext ≤ 2^96 + (2^28 - 4) * 2^20`).
- **`audit.py` and `Coupling8` definitions (referee fix 2).** `honestOfWitness`, `modelOfWitness` and `couplingOfMarginalAsks` are `def`s that the theorem-only audit does not list. Not applied: the frozen `axioms.tsv` stays as recorded.
