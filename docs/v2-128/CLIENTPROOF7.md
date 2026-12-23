# Shared externals and reduced hypotheses for the client comparison

I reduced the hypotheses and external-axiom footprint of `V2.Coupling.Fifteen.clientSix` from [the previous client comparison](CLIENTPROOF6.md) on [PIN-5](V2-PIN-5.md) and restated the result as `V2.Coupling.Fifteen.clientSeven`. Extending the [shared-externals recipe](JOINT.md) to the client and prover translations eliminates `ZeroizingNewTransparent` completely, discharges 33 of the 35 fields of `ClientProverAgreement`, and lowers the `#print axioms` count of the headline theorem from 77 to 39 by removing 40 duplicated `AspisV2Client.*` external declarations. The remaining premises are organised into explicit contracts for the two cross-type opaque standard-library axioms (`CrossTypeParametricity`), quantifier-free bit-reversal totality (`BitReversalTotal`), honest-device buffer allocations (`HonestDeviceAllocations`), honest-user request validity (`HonestInputPrecondition`, verified on a real PIN-5 withdrawal witness in the Lean kernel), and durable storage with callback publication (`Store.DurableStorage` and `DurablePublicationContract`).

## Before and after statements

Both theorems bound the statistical distance between the split browser-worker client execution and the ideal simulation by the same proved expression `620901 / 10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi)`. In `clientSix` ([`comparison.py`](clientproof6/comparison.py)), the theorem took eleven separate hypotheses alongside `io : Store.DurableStorage`:

```lean
theorem V2.Coupling.Fifteen.clientSix
    (ok : ∀ x j, Construction.ValidInput (args x j))
    (fields : ∀ x j, Construction.Request.fields (args x j) = Construction.Request.inputs (pay x j))
    (after : ∀ x j, Construction.Request.correctTree (pay x j))
    (std : ClientProof.Seeded.ZeroizingNewTransparent)
    (agree : ClientProof.Iso.ClientProverAgreement)
    (new : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w))
    (published : ∀ x z, Runtime.publication (H x z) mode supply (cb x z))
    (calls : ∀ x z j s i, Workspace.requiredCalls (H x z) (st x j) (tr x j) (block (attemptSeed (H x z) s i)))
    (large : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (budget : r ≤ rMax) :
    Close ... (620901/10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi))
```

In `clientSeven` ([`comparison7.py`](clientproof7/comparison7.py)), the theorem takes five structured hypotheses alongside `io : Store.DurableStorage`:

```lean
theorem V2.Coupling.Fifteen.clientSeven
    (honest : ClientProof.HonestInputPrecondition pay args r)
    (param : ClientProof.Iso7.CrossTypeParametricity)
    (alloc : ClientProof.HonestDeviceAllocations w lo hi)
    (published : ∀ x z, ClientProof.DurablePublicationContract (H x z) mode supply (cb x z))
    (reversals : ClientProof.BitReversalTotal) :
    Close ... (620901/10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi))
```

| Hypothesis in `clientSix` | Disposition in `clientSeven` | Evidence or reason |
|---|---|---|
| `std : ZeroizingNewTransparent` | Eliminated | Proved by `rfl` via unified `_root_.zeroize.Zeroizing` in [`SecretPair7.lean`](clientproof7/SecretPair7.lean) (`wrapC_eq_wrapP`, `readC_eq_readP`). |
| `agree : ClientProverAgreement` (35 fields, including `DropTransparent`) | Reduced to 2 fields (`CrossTypeParametricity`) | 5 fields proved with zero external axioms from concrete `AspisV2.FunsExternal` definitions; 28 fields discharged by `rfl` or congruence via unified `_root_.*` externals; 2 opaque `PIN5_BASE` axioms remain at distinct per-crate Lean types ([`IsoBase7.lean`](clientproof7/IsoBase7.lean)). |
| `calls : ∀ x z j s i, Workspace.requiredCalls ...` | Narrowed to `BitReversalTotal` | Quantifier-free alias for `Interval.reversals`; `i = 0` proved from `SharedLoPoints.new 1024`, while `1 ≤ i < 2048` and `U8.reverse_bits` remain opaque in read-only `PIN5_BASE` ([`HonestPremises.lean`](clientproof7/HonestPremises.lean)). |
| `new`, `large`, `small` (three allocation equalities) | Grouped as `HonestDeviceAllocations` | Kept as an explicit named premise per the 19 December 2026 allocation policy, with all buffer sizes documented in [`HonestPremises.lean`](clientproof7/HonestPremises.lean). |
| `ok`, `fields`, `after`, `budget` (four user-input premises) | Grouped as `HonestInputPrecondition` | Joint satisfiability proved in the Lean kernel on the real PIN-5 withdrawal witness `step3_withdrawal_C1_to_C2` ([`withdrawal_witness.py`](clientproof7/withdrawal_witness.py)). |
| `io : Store.DurableStorage` and `published : Runtime.publication` | Retained as `Store.DurableStorage` and `DurablePublicationContract` | Explicitly documented durable-storage and callback-publication contract from [CLIENTPROOF2](CLIENTPROOF2.md#durable-reservations-and-callbacks) and [CLIENTPROOF](CLIENTPROOF.md#runtime-contracts). |

## Shared externals and cross-type parametricity

The script [`externals.py`](clientproof7/externals.py) invokes [`joint_externals_pin5.py`](pin5/joint_externals_pin5.py) in `--mode client` and forwards the two remaining debug-formatting declarations (`Box.Insts.CoreFmtDebug.fmt` and `Slice.Insts.CoreFmtDebug.fmt`) to `_root_.*` alongside the shared standard-library, zeroize, and hash declarations. It edits only the hand-supplied `AspisV2Client/TypesExternal.lean` (SHA-256 `ab5f3b51b3b063dd4e322bd7c10217613ce1d7fbc2de6c29422b609ffd88d2ae`) and `AspisV2Client/FunsExternal.lean` (SHA-256 `f44a670a7b271605ed6a8b0028b475de7b85a1fa2ceacc8a42342b83a9780021`), leaving the Aeneas-generated `AspisV2Client/Types.lean` (`c599b5061106b7cd2c9ec1fa0d602473de41b4ca05a14ada4be31acc9126e7d0`) and `AspisV2Client/Funs.lean` (`dd53cea737fcbf5d69d37506cb7166d2fb2ab2134fe8bfe9b5cf02dce7a83d6c`) byte-identical to PIN-5R5.

No field of `ZeroizingNewTransparent` or `ClientProverAgreement` compares different crate versions, because both crates link the pinned `rustc nightly-2026-09-17` standard library and `zeroize 1.8.1`. Under the unified externals, `AspisV2Client.zeroize.Zeroizing` and `AspisV2Prover.zeroize.Zeroizing` are definitionally equal to `_root_.zeroize.Zeroizing`, so [`SecretPair7.lean`](clientproof7/SecretPair7.lean) proves `wrapC_eq_wrapP` and `readC_eq_readP` by `rfl`. From those two identities, `constructedPair7` and `resumeBoth7` eliminate `ZeroizingNewTransparent` without replacing it by any substitute premise.

The 35 fields of `ClientProverAgreement` partition into three groups in [`IsoBase7.lean`](clientproof7/IsoBase7.lean). Five declarations (`core::mem::drop`, `Option::branch`, `Option::from_residual`, `Slice::ne` against fixed arrays, and `Slice::as_chunks`) already have concrete definitions in `AspisV2.FunsExternal`, so I proved `drop_transparent_proved` (discharging `DropTransparent` by `rfl`) and their relational preservation lemmas using only Lean's three logical axioms. Twenty-eight unified `_root_.*` declarations (covering `BTreeSet`, `Zeroizing`, `Zeroize`, `Iterator::any`, `Slice::sort_unstable`, `Vec::dedup`, `Vec::truncate`, `Vec::clear`, `Vec::into_boxed_slice`, `Box<[T; N]>::try_from`, `Range::contains`, `Debug::fmt` on boxes and slices, tuple and array ordering traits, and `u32`/`u8` bit reversal) are instantiated only at identical Lean types across the two translations, so they hold by `rfl` or congruence in [`IsoBase7.lean`](clientproof7/IsoBase7.lean) and the synthesised relational engine [`gen_iso7.py`](clientproof7/gen_iso7.py).

Only two declarations remain in `V2.ClientProof.Iso7.CrossTypeParametricity`: `_root_.core.result.Result.is_err` (invoked on `Result () verifier.Error`, where `AspisV2Client.aspis_verifier.Error` and `AspisV2Prover.aspis_verifier.Error` are separate Aeneas inductives) and `_root_.alloc.vec.Vec.try_reserve_exact` (invoked on `Vec (Point M31)` and `Vec PoolV1PairCopyRowLinkV1`, where `Point` and `PoolV1PairCopyRowLinkV1` are separate Aeneas structures in the two crates). Both are single shared declarations in read-only `PIN5_BASE` (`AspisV2Prover/FunsExternal.lean`), so Lean cannot inspect their bodies to relate them across distinct type arguments without parametricity. Using `CrossTypeParametricity`, `IsoEngine7`, `IsoBatch7a`, `IsoBatch7b`, and `MonoIso7` re-prove `sharedLo_from_new`, `monoEqProver`, and `reservedSuffix7_of_param` for all 71 inductive type relations and 1,671 relational theorems.

## Bit-reversal totality

Inspecting the translated code of `ProverSessionC1.start_attempt`, `WorkerScratch24.new`, and `SharedLoPoints.new` explains what can and cannot be derived from a successful first attempt. `ProverSessionC1.start_attempt` contains zero calls to `U32.reverse_bits` or `U8.reverse_bits`. `WorkerScratch24.new` calls `SharedLoPoints.new 1024#usize`, which evaluates `_root_.core.num.U32.reverse_bits` on `0#u32` through `1023#u32`, and in [`HonestPremises.lean`](clientproof7/HonestPremises.lean) I proved `u32_reverse_bits_zero_of_sharedLo` showing that `SharedLoPoints.new 1024#usize = .ok (.Ok lo)` witnesses totality of `_root_.core.num.U32.reverse_bits 0#u32`.

Neither `start_attempt` nor the constructor allocations ever call `_root_.core.num.U32.reverse_bits` on the non-zero block offsets `1024 * i` (`1 ≤ i < 2048`) or `_root_.core.num.U8.reverse_bits` on any byte, and both functions remain opaque axioms in read-only `PIN5_BASE` (`AspisV2Prover/FunsExternal.lean`, lines 74 and 81). Totality at those arguments therefore cannot be proved from `start_attempt` while `PIN5_BASE` is fixed. Because `Workspace.requiredCalls` only used the successful-attempt hypothesis to guard `Interval.reversals`, I replaced the five-quantifier `∀ x z j s i, Workspace.requiredCalls ...` with the quantifier-free Rust standard-library totality premise `BitReversalTotal := Interval.reversals` via `requiredCalls_of_bitReversalTotal`.

## Explicit honest-device allocations

Per the 19 December 2026 allocation policy, allocation success is stated as an explicit named premise of the honest-user theorem and is never adopted as a runtime row. In [`HonestPremises.lean`](clientproof7/HonestPremises.lean), `V2.ClientProof.HonestDeviceAllocations w lo hi` collects the three exact constructor allocations:

1. `worker_scratch : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w)` (`876,528` bytes per worker scratch instance): `shared1024` (`1,024 × CM31`, `8,192` bytes), `dom.xy` (`1,024 × Point<M31>`, `8,192` bytes), `dom.lvl_even[0..8]` (`1,020 × u32`, `4,080` bytes), `dom.lvl_tmp` (`1,024 × M31`, `4,096` bytes), `c1_leaf_bufs` (`1,024 × 512` bytes, `524,288` bytes), `c2_leaf_bufs` (`1,024 × 160` bytes, `163,840` bytes), `folded_leaf_bufs` (`256 × 160` bytes, `40,960` bytes), `ch[0..4]` and `scratch` (`5 × 1,024 × M31x4`, `81,920` bytes), `block_leaves` (`1,024 × [u8; 32]`, `32,768` bytes), and `sub_buf` (`256 × [u8; 32]`, `8,192` bytes).
2. `shared_lo_1024 : AspisV2Prover.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo)` (`1,024 × CM31`, `8,192` bytes).
3. `shared_lo_256 : AspisV2Prover.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi)` (`256 × CM31`, `2,048` bytes).

## Honest-input precondition and real withdrawal witness

The four hypotheses describing the user's own requests (`ValidInput`, matching public fields, `correctTree`, and `r ≤ rMax`) are collected into `V2.ClientProof.HonestInputPrecondition pay args r` in [`HonestPremises.lean`](clientproof7/HonestPremises.lean). To confirm that all four fields are jointly satisfiable by a real payment rather than vacuously consistent, [`withdrawal_witness.py`](clientproof7/withdrawal_witness.py) reads the pinned PIN-5 withdrawal statement [`step3_withdrawal_C1_to_C2.statement.bin`](b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.statement.bin) (from WRAP3 and WRAP4) together with its witness fields ([`WithdrawalFields.lean`](extract5/WithdrawalFields.lean)) and emits `RealWithdrawalWitness.lean`.

In `RealWithdrawalWitness.lean`, the theorem `V2.ClientProof.RealWitness.realWithdrawal_honestInput` proves `HonestInputPrecondition` for that real withdrawal at `r = 1` by evaluating all 53 Poseidon2-24 permutations (owner key, spent note commitment, pair leaf, 20-level Merkle opening path, nullifier, derived change salt, change note commitment, zero-padded second output slot, candidate pair leaf, and 20-level append path onto the live lane snapshot) directly inside the Lean kernel without `native_decide`. The `#print axioms` check confirms that `realWithdrawal_honestInput` depends only on `Classical.choice`, `Quot.sound`, and `propext`.

## Durable-storage and callback publication contract

`clientSeven` retains `io : Store.DurableStorage` and states callback publication through `DurablePublicationContract` (an alias for `Runtime.publication`). These two fields form the durable-storage contract already defined in [`Durable.lean`](clientproof2/Durable.lean) and [`Invocation.lean`](clientproof2/Invocation.lean) and documented in [CLIENTPROOF2](CLIENTPROOF2.md#durable-reservations-and-callbacks) and [CLIENTPROOF](CLIENTPROOF.md#runtime-contracts): under exclusive access each log append persists one record atomically (`append d r = .ok (d ++ [r])`), reopening returns the exact committed record list (`reopen d = .ok d`), and on every ready worker phase the driver callback returns the completed ticket buffer for the scheduled plan.

## Remaining premises

Target not yet established. `V2.Coupling.Fifteen.clientSeven` remains conditional on `HonestInputPrecondition`, `CrossTypeParametricity`, `HonestDeviceAllocations`, `Store.DurableStorage`, `DurablePublicationContract`, and `BitReversalTotal`. The proved conditional bound remains `620901 / 10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi)`, with no bound proved here on `discrepancy`. The [remaining coupling obligations](COUPLING15.md#outstanding-work) include identifying the model draws, proving the opening and certificate equations, connecting runtime reads and rollback, proving the concrete hash step, and linking the translated functions to the compiled binaries. This milestone adds no new compute-unit measurement and does not establish the overall objective of more than 128 bits of classical security without grinding within 1,300,000 CU for verification and settlement including pool operations in one transaction after proof staging.

## Measurements, axiom audit and reproduction

I started from merge commit `31c24a179b0` on branch `v2-128-clientproof7` and verified all 38 checks in `pin_check5.sh` (PIN-5). The pinned translation hashes begin with `323ccaad` (`AspisV2`), `6dd16b61` (`AspisV2Prover`), `5b6689ea` (`AspisV2Pool`), and `dd53cea7` (`AspisV2Client`, with `Types.lean` `c599b506`). All experimental sources remain reproducible Python overlays on base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, with no files modified outside `docs/v2-128`.

I compiled every target on `BUILD_HOST` in fresh per-package object directories under `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `-j1` (read-only PIN-5 caches `PIN5_BASE`, `MAIN`, `COUPLING15`, and `BCHLINK_LIB` on `LEAN_PATH`, with no mixed pins). Across all [209 recorded runs](clientproof7/runs.tsv) at source revision `441ad38c6000d6ee8e1aac21a73a238fe4a00e37`, measured summed wall time was 786.63 seconds (161.89 seconds for the 10 new `proof7` targets), peak process RSS across all 209 targets was 6,251,156 KiB (`proof6/CommitEquiv`) and 5,599,460 KiB within `proof7` (`proof7/RealWithdrawalWitness`), every target exited with status 0, and swap count was 0 throughout.

| Target | Exit | Wall seconds | Peak RSS in KiB | Swaps |
|---|---:|---:|---:|---:|
| `proof7/SecretPair7` | 0 | 1.66 | 4,803,452 | 0 |
| `proof7/HonestPremises` | 0 | 1.60 | 4,805,016 | 0 |
| `proof7/IsoBase7` | 0 | 2.01 | 4,834,984 | 0 |
| `proof7/IsoEngine7` | 0 | 5.66 | 4,956,624 | 0 |
| `proof7/IsoBatch7a` | 0 | 4.53 | 4,957,664 | 0 |
| `proof7/IsoBatch7b` | 0 | 16.94 | 5,392,020 | 0 |
| `proof7/MonoIso7` | 0 | 2.43 | 4,885,520 | 0 |
| `proof7/ClientSevenBound15` | 0 | 3.42 | 4,903,760 | 0 |
| `proof7/RealWithdrawalWitness` | 0 | 122.07 | 5,599,460 | 0 |
| `proof7/AuditClientSeven` | 0 | 1.57 | 4,856,348 | 0 |

The audit module `AuditClientSeven` checked [47 public theorem `#print axioms` reports](clientproof7/axioms.tsv) (including `V2.Coupling.Fifteen.clientSeven`, `V2.ClientProof.RealWitness.realWithdrawal_honestInput`, and the three top-level synthesised relational theorems `SharedLoPoints.new`, `commit_c1_f5`, and `commit_helpers`) with zero warnings, zero errors, zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `Lean.trustCompiler`. Of those 47 reports, 22 depend only on `propext`, `Classical.choice`, and `Quot.sound`.

The headline theorem `V2.Coupling.Fifteen.clientSeven` depends on **39** axioms, down from **77** in `V2.Coupling.Fifteen.clientSix` (verified by [`audit.py`](clientproof7/audit.py)). The 39 axioms consist of Lean's 3 logical axioms (`Classical.choice`, `Quot.sound`, `propext`), 35 shared `_root_.*` external declarations, and 1 client-only driver enum (`AspisV2Client.f5w24_prover.wallet_driver.Selected`). Unifying the externals removed 40 `AspisV2Client.*` declarations (5 replaced by concrete zero-axiom definitions in `AspisV2.FunsExternal`, 33 collapsed onto existing `_root_.*` declarations, and 2 host/fast hash declarations redirected from `AspisV2Client.*` to their shared `_root_.*` counterparts), giving a net reduction of 38 axioms.

I regenerated all 209 source files from scratch in an empty directory on `BUILD_HOST` with [`check.sh`](clientproof7/check.sh) (`--check`) and verified every recorded SHA-256 hash. To reproduce the source check, set `PIN5_BASE` as in [CLIENTPROOF4](CLIENTPROOF4.md#reproduction) and run `bash "$V2/clientproof7/check.sh" --check` from an empty directory with `V2` pointing to `docs/v2-128`. For full compilation and axiom verification against `axioms.tsv`, use another empty directory, set `PIN5_BASE`, `COUPLING15`, `MAIN`, `LEAN_BIN_DIR`, `BCHLINK_LIB`, and `AENEAS_LEAN` as in CLIENTPROOF4, and omit `--check`.
