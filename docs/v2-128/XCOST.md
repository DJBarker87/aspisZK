> **Referee note (lead, 20 Dec):** REFEREE-XCOST.md is REJECT-FOR-REVISION. `RealizesGeometry` and `Codes` are incompatible at `v2Geometry` (the (1+t^2)^512 leaf scaling), so `costed_transform`/`costed_byteOracle` are not instantiated on real V2; `Cost/Security.lean` assumes a shared trie across submissions that `extractCostM` does not build (without sharing, Q=2^96, k=2^40 gives 17.82 bits, not 37.62) and is not linked to `Cost/Extractor.lean`; the non-vacuity witnesses are degenerate; Table 1 swaps two cost pairs. The claims below are superseded until a repair is refereed.

# Extraction cost accounting for Aspis V2

Aspis V2 is an experimental Circle STARK payment verifier for Solana targeting more than 128 bits of classical security without grinding and at most 1,300,000 compute units for verification and pool settlement in one Solana transaction after proof staging. Target not yet established. Establishing that full objective still requires accepted-run refinement of the pinned rewritten verifier (`AspisV2/Funs.lean`, `d43f8547...`, SBF ELF `86bd5702...`) and prover (`AspisV2Prover/Funs.lean`) to the soundness and privacy models, closing the remaining prover rank and oracle-consistency obligations, resolving the SHA-256 birthday scale at 2^128 calls, verifying Poseidon2 fixed-permutation assumptions, and establishing correspondence across the Solana runtime, SBF compiler and pool settlement boundary.

This document records the formal completion of extraction cost accounting in the Lean 4.36 tree under `docs/v2-128/lean436/Cost/`. Earlier Lean passes (`P5/Eliminate.lean`, `P5/Dense.lean`, `P6/Data.lean`, `P6/Run.lean`, `P6/Win.lean`) left four accounting gaps. First, the earlier 47,617,280 elimination count and 985,435,588 analytical figure did not meter the full extraction algorithm inside Lean, leaving fibre filtering, matrix assembly, witness readout and payment-relation checking uncounted inside six abstract callbacks. Second, the earlier model mixed extension-field operations over `G = F_p^10` with abstract callback counts and linear-scan Merkle comparisons of order `O(N * q)`. Third, the earlier extractor relied on noncomputable data in its bridge to `V2.Sound.IOP.extract`. Fourth, the metered extractor theorem applied only to the grouped random oracle (`RO.run`) rather than the byte-string random oracle (`Packing.byteRun`).

We close all four gaps inside `docs/v2-128/lean436/Cost/`. We define a computable cost-instrumented extractor in a writer monad `CostM` that charges every base-field addition, base-field multiplication, base-field inversion, comparison, memory read and binary-trie step in one uniform base-field unit over `M = ZMod (2^31 - 1)`. We prove that this instrumented extractor produces the same output as the existing Lean extractors (`V2.Dense.run`, `V2.Sound.RO.Metered.recover` and `V2.Sound.IOP.extract`), we prove closed-form upper bounds on its exact operation counts derived directly from the V2 parameters, we wire the instrumented extractor into both the grouped random-oracle theorem and the byte-string random-oracle theorem (together with the payment conservation consequence), we verify in Lean over exact rationals that charging the proved extractor cost to the reduction preserves every concrete security-bit figure in [PROOF128.md](PROOF128.md), and we exhibit concrete Lean non-vacuity instances on real V2 data for every headline theorem.

## 1. Cost model and base-field arithmetic

Every executable routine in `docs/v2-128/lean436/Cost/` returns a value paired with an explicit six-coordinate cost record `OpCost` in the writer monad `CostM`. The six coordinates count base-field additions and subtractions over `M` (`fieldAdd`), base-field multiplications over `M` (`fieldMul`), base-field inversions over `M` (`fieldInv`), equality and ordering comparisons (`cmp`), table, matrix and log memory reads (`memRead`), and bit-level binary-trie transitions (`trieStep`). The total arithmetic count `fieldOps` sums the first three coordinates, and the total elementary operation count `total` sums all six coordinates.

To eliminate unit mixing between `M`, `F = M[X]/(X^5 - X - 6)` and `G = F[Y]/(Y^2 + 1)`, `Cost/Field.lean` implements explicit computable tuples `F5` and `G10` over `M` and proves bijective ring homomorphisms `F5.toF` and `G10.toG` into `V2.Sound.F` and `V2.Sound.G`. Every extension-field operation is decomposed into base-field operations in `CostM` and priced by exact proved identities.

| Operation | `fieldAdd` | `fieldMul` | `fieldOps` (proved) | Where used in extraction |
|---|---:|---:|---:|---|
| `F5.addM` / `F5.subM` | `5` | `0` | `5` | Quintic arithmetic inside `G10` |
| `F5.mulMM` (`M × F5`) | `0` | `5` | `5` | Base-field scaling of quintic elements |
| `F5.mulM` (`F5 × F5`) | `28` | `25` | `53` | Multiplication modulo `X^5 - X - 6` |
| `G10.addM` / `G10.subM` | `10` | `0` | `10` | Affine batching, butterflies and Horner sums |
| `G10.mulMM` (`M × G10`) | `0` | `10` | `10` | Scaling by base-field coordinates and doubling factors |
| `G10.mulF5M` (`F5 × G10`) | `48` | `58` | `106` | Scaling the two helper columns and the mask column |
| `G10.mulM` (`G10 × G10`) | `116` | `106` | `222` | Cubic Horner folds over `G` |

Exploiting the exact operand types (`M × G10` for the 26 base columns, butterfly scales and final-polynomial doubling factors, and `F5 × G10` for the three quintic columns) reduces the proved arithmetic count of the fibre filter from the conservative 187,300,613,572 base-field figure estimated in [PROOF128.md](PROOF128.md) to 13,551,796,224 base-field operations.

## 2. Stage-by-stage proved extractor bounds

The complete extractor `extractCostM` runs seven stages in sequence on a random-oracle log of length `q` and the pinned V2 parameters (`N = 2^21 = 2,097,152` fibres, `21` opening queries, `27` base columns and `30` total committed columns, `256 × 364` interpolation matrix, `1,024` Boolean trace rows across `57` width-24 Poseidon2 blocks and `133` copy links).

1. **Binary-trie log indexing (`Cost/Trie.lean`).** Rather than scanning the `q`-entry oracle log linearly for each of the `2 * 2^21 + 2^19` Merkle leaves (which took `O(N * q)` comparisons in `P5/Lookup.lean` and `P6/Merkle.lean`), `buildLogTrieM` inserts each log entry once into a 256-bit binary trie indexed by digest bits, storing the chronological log index alongside the preimage key. Each log entry costs exactly `256` trie transitions, `256` bit comparisons and `1` log read (`indexEntryCost.total = 513`).
2. **Merkle leaf recovery (`Cost/Trie.lean`, `Cost/Extractor.lean`).** For each of the `2^21` leaves in `C1`, `2^21` leaves in `C2` and `2^19` leaves in `folded`, `recoverLeavesSpecM` (taking a computable `PathSpec` with no field-instance dependencies, and definitionally equal to `recoverLeavesM` on `PathSpec.ofLayout layout`) descends 21 binary-trie levels from the commitment root, enforcing chronological order (`idx < root.pre.length`) with one comparison per level. Each of the `(2 * 2^21 + 2^19) * 22 = 103,809,024` lookups traverses at most 256 trie edges independent of `q`, yielding at most `79,932,948,480` total elementary steps (`0` field operations) and matching `RO.complete` exactly on every hash-clean log.
3. **Fibre geometry and support scan (`Cost/Fibre.lean`).** The scan `filterFibresM` inspects up to `N = 2^21` fibres in `scan.order`, stopping as soon as 256 fibres pass both exact folding checks. At each fibre it computes three circle points from the `2048`-entry and `1024`-entry factor tables, nine circle doublings, six base-field inversions and inverse butterfly scales (`fibreGeomM`, 58 `M`-ops and 6 reads), batches all 30 columns across the four circle lanes (`4 * 868 = 3,472` `M`-ops and 236 reads), runs the circle inverse transform and cubic Horner fold (`816` `M`-ops), runs the line inverse transform, second cubic Horner fold and 64-coefficient final-polynomial butterfly evaluation (`2,096` `M`-ops), and compares both residuals to zero (`20` `M`-comparisons). One fibre costs at most `6,462` base-field operations, `20` comparisons and `396` memory reads, matching `V2.Sound.IOP.support` identically.
4. **Base-field matrix assembly (`Cost/Elim.lean`).** Because the 27 witness columns and all circle and line nodes lie in the base field `M`, `assembleM` constructs the `256 × 364` augmented system directly over `M` rather than over `G`. Each of the 256 rows computes seven doublings (`21` `M`-ops), expands the 256 doubling-basis products (`255` `M`-muls and `263` reads), and applies the four-point inverse circle transform to all 27 base columns (`27 * 12 = 324` `M`-ops and `216` reads), giving `600` `M`-ops and `481` reads per row (`153,600` `M`-ops and `123,136` reads in total).
5. **Array-materialised dense Gauss-Jordan elimination over `M` (`Cost/Elim.lean`).** Following the dimension-derived pivot structure of `P6/Pivot.lean`, `solveM` executes 256 pivot steps directly over `M`. Each step scans the remaining rows for a nonzero pivot (up to `256` reads and `256` comparisons, summing to `32,896` across the triangular loop), swaps the pivot row (`728` reads), normalises the pivot row into a materialised array (`1` inversion and `364` multiplications), and eliminates the remaining 255 rows (`255 * 728` base-field ops and reads plus `256` row-index comparisons). Across all 256 pivots this produces at most `47,617,280` base-field operations (all in `M`), `98,432` comparisons and `47,901,824` memory reads, and lifting the solved `M`-matrix along `D.e ∘ D.b` equals `V2.Dense.calculate` over `G`.
6. **Witness readout (`Cost/Elim.lean`).** `readWitnessM` unpacks all `27 × 1,024 = 27,648` witness cells through the row involution `Payment.perm`, charging exactly `27,648` memory reads and matching `V2.Dense.read`.
7. **Full payment-relation verification (`Cost/Check.lean`).** Replacing the uncounted `d.check` callback, `checkWitnessM` evaluates every Poseidon2-24 transition equation across all 57 blocks (`627` active rows, bounded uniformly across `1,024` rows), all `96` unpacked payment-lane slots per row (initialisation, chunk padding, occupancy, Merkle path selection, 30-bit binary decompositions, conservation, public digests and scalars), and all `133` copy links directly over `M`. We prove `(checkWitnessM s a).val = true ↔ Valid (Payment.relation s D) a`, with at most `6,612,992` base-field operations, `129,277` comparisons and `9,502,960` memory reads.

The table below collects the exact kernel-checked upper bounds for every stage. All counts in the `Cost/` columns are proved theorems in Lean; the two rightmost columns recall the earlier analytical estimates from [PROOF128.md](PROOF128.md) and `Sound/Count.lean` for comparison.

| Stage | `fieldAdd` | `fieldMul` | `fieldInv` | `fieldOps` (proved, `M`) | `cmp` | `memRead` | `trieStep` | `total` (proved) | Earlier estimate (`PROOF128.md`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| Log indexing (per entry `q`) | `0` | `0` | `0` | `0` | `256` | `1` | `256` | `513` | `O(q)` unpriced |
| Merkle leaf recovery | `0` | `0` | `0` | `0` | `26,678,919,168` | `26,678,919,168` | `26,575,110,144` | `79,932,948,480` | `35,433,480,192` edges (est.) |
| Fibre scan (`N = 2^21`) | `6,853,492,736` | `6,685,720,576` | `12,582,912` | `13,551,796,224` | `44,040,193` | `830,472,192` | `0` | `14,426,308,609` | `187,252,604,928` `M`-ops (est.) |
| Length test (`= 256`) | `0` | `0` | `0` | `0` | `1` | `0` | `0` | `1` | Uncounted |
| Matrix assembly (`256 × 364`) | `58,880` | `94,720` | `0` | `153,600` | `0` | `123,136` | `0` | `276,736` | `180,992` ops (est.) |
| Dense elimination (`256 × 364`) | `23,761,920` | `23,855,104` | `256` | `47,617,280` | `98,432` | `47,901,824` | `0` | `95,617,536` | `47,617,280` (caller formula in `P5`) |
| Witness readout (`27 × 1024`) | `0` | `0` | `0` | `0` | `0` | `27,648` | `0` | `27,648` | Uncounted |
| `Payment.relation` check | `3,368,960` | `3,244,032` | `0` | `6,612,992` | `129,277` | `9,502,960` | `0` | `16,245,229` | `210,372` `M`-ops (est.) |
| **Per-acceptance total** | **`6,880,682,496`** | **`6,712,914,432`** | **`12,583,168`** | **`13,606,180,096`** | **`26,723,187,071`** | **`27,566,946,928`** | **`26,575,110,144`** | **`94,471,424,239`** | `2^38 = 274,877,906,944` allowance |

For any oracle log `l` of length `q`, `extractCostM_total_bound` proves that the full cost-instrumented extractor executes at most `513 * q + 94,471,424,239` elementary operations. The per-acceptance arithmetic count `13,606,180,096` (`< 2^33.67`) is 13.77 times smaller than the 187,300,613,572 base-field cap of [PROOF128.md](PROOF128.md), and the all-inclusive elementary step bound `94,471,424,239` (`< 2^36.46 < 2^37`) remains 2.91 times below the `2^38` per-extraction allowance used in the security tables of [PROOF128.md](PROOF128.md) even after counting every trie transition, comparison, memory read, pivot search, row swap, witness read and relation check.

## 3. Equivalence and random-oracle soundness wiring

In `Cost/Extractor.lean` we prove three equivalence and soundness theorems connecting `extractCostM` directly to the existing V2 soundness stack without `sorry` or new axioms.

1. **Exact output equivalence (`extractCoreM_eq_dense_run` and `extractCostM_eq_metered_recover`).** Under any `RealizesGeometry D tableA tableB` and matching concrete leaf layout `LayoutMatches layout cl`, `extractCoreM` returns the exact same `Option (Witness M)` as `V2.Dense.run`, and on every hash-clean grouped log `l` with authenticated `Paths`, `extractCostM` returns the exact same `Option (Witness M)` as `V2.Sound.RO.Metered.recover`.
2. **Grouped-RO soundness (`costed_transform`).** Outside failure probability `Q * ε + J Q`, every clean accepting submission in `RO.run policy Q [] w` yields a valid witness via `extractCostM` whose total elementary cost is at most `513 * l.length + 94,471,424,239`.
3. **Byte-string-RO soundness with spend conservation (`costed_byteOracle`).** Wiring through `Exchange.reduction` (`P5/Transport.lean`), `Sequential.restore` (`P9/Bound.lean`), `Online.execution` (`P10/Sequential.lean`) and `Payment.spend` (`P7/Spend.lean`), outside probability `Q * (factor * readLimit) + J Q` (with `factor - 1 < 2^-95` and `factor * readLimit < R`), every accepting byte-string transcript in `Exchange.byteRun u Q [] y` admits a clean lifted log of length at most `Q` on which `extractCostM` returns a valid witness `y` within `513 * Q + 94,471,424,239` elementary operations, and `y` satisfies the 30-bit value bounds, note-slot bindings, withdrawal payout check and exact conservation identity `input = paid + change + fee`.

## 4. Concrete security check under the proved extraction cost

In the campaign security bound of [PROOF128.md](PROOF128.md) and `Sound/Campaign.lean`, an adversary with `Q` external SHA-256 reads, `A` auxiliary reads, `k` verified submissions (`1,369` verifier SHA-256 calls per submission, total `S = Q + A + 1,369 * k`) and `U` adversary work induces a Poseidon2-24 fixed-permutation reduction budget `t`. Charging our proved extractor bound directly to the reduction gives

```text
t = U + 513 * (Q + A + 1,369 * k) + 94,471,424,239 * k
```

In [PROOF128.md](PROOF128.md) (`proof128.py:309`) the illustrative total reduction budget was `t_est = 2^12 * S + 2^38 * k` (allocating `3,840 * S` to the adversary, `256 * S` to log indexing and `2^38 * k` to extraction). Replacing `256 * S + 2^38 * k` by our proved `513 * S + 94,471,424,239 * k` with the same `U = 3,840 * S` adversary work gives `t_proved = 4,353 * S + 94,471,424,239 * k`.

In `Cost/Security.lean` we prove rational upper bounds on the Poseidon2-24 collision and preimage term `P(t, h)` and on the full combined campaign bound `Q * readLimit + k * submitLimit + J(S) + P(t, h)` directly in Lean over `ℚ`. The table below compares the exact rational negative base-2 logarithms (computed in Python from the exact definitions in `proof128.py` and `Cost/Security.lean`) alongside the Lean-proved theorem bounds.

| Regime (`A = 0, h = 1, U = 3,840 * S`) | `log2(t_proved)` | `P(t_proved, 1)` (exact, bits) | Lean-proved `P` bound | Combined bound, [PROOF128.md](PROOF128.md) (bits) | Combined bound with proved extractor cost (bits) | Lean-proved combined bound |
|---|---:|---:|---|---:|---:|---|
| `Q = 0, k = 1` (fresh submission) | `36.459` | `234.912` | `< 2^-234` | `133.546341` | `133.546341` | `< 0.701 * 2^-133` (`> 133.51` bits) |
| `Q = 2^64, k = 1` | `76.088` | `155.654` | `< 2^-155` | `69.624793` | `69.624793` | `< 0.66 * 2^-69` (`> 69.59` bits) |
| `Q = 2^80, k = 1` | `92.088` | `123.654` | `< 2^-123` | `53.624793` | `53.624793` | `< 0.66 * 2^-53` (`> 53.59` bits) |
| `Q = 2^96, k = 1` | `108.088` | `91.654` | `< 2^-91` | `37.624793` | `37.624793` | `< 0.66 * 2^-37` (`> 37.59` bits) |
| `Q = 2^120, k = 1` | `132.088` | `43.654` | `< 2^-43` | `13.258403` | `13.258403` | `< 2^-13` (`> 13.00` bits) |
| `Q = 2^96, k = 2^40` | `108.088` | `91.654` | `< 2^-91` | `37.624793` | `37.624793` | `< 0.66 * 2^-37` (`> 37.59` bits) |

At every row of [PROOF128.md](PROOF128.md)'s table, charging the proved extractor cost leaves the combined security figure unchanged to six decimal places. On a single fresh submission (`Q = 0, k = 1`), the Poseidon2-24 reduction term tightens from `2^-231.830` to `2^-234.912` because `94,477,383,496 < 2^37 < 2^38`. Even in the multi-extraction extreme where every submission triggers full worst-case deterministic extraction (`Q = 0, U = 0`), `multi_extraction_safe_below_crossing` proves `P(extractorWork 0 0 (2^116), 1) < 1 / 2`, and exact rational bisection places the `P < 1 / 2` crossing at `k = 2^116.955868`, above [PROOF128.md](PROOF128.md)'s submission-envelope crossing of `2^116.788599`.

## 5. Non-vacuity on real V2 data

To confirm that none of the headline theorems holds vacuously, `Cost/NonVacuity.lean` constructs concrete Lean witnesses over the real V2 field tower `(M, F, G)` and V2 parameters:

1. Concrete nonzero `F5` and `G10` operands exercising `F5.mulM` (`53` `M`-ops) and `G10.mulM` (`222` `M`-ops) with verified ring homomorphisms (`nonvacuity_field_arithmetic`).
2. A concrete 22-entry hash-clean 21-level binary Merkle log `log21` over `Bytes` with distinct 256-bit digests, verifying `Clean`, `Opens`, trie construction cost `22 * 513`, exact leaf recovery via `trieDescendM`, and lookup cost bound (`nonvacuity_trie_merkle`).
3. A concrete `256 × 364` augmented matrix `sampleAug` over `M` encoding a nontrivial `27 × 1,024` witness `sampleWitness`, verifying exact recovery via `solveM` and `readWitnessM` alongside the `47,617,280` arithmetic and `95,617,536` total bounds (`nonvacuity_elim_256x364`).
4. The actual V2 circle generator `g = (2, 1268011823)` (`g.x^2 + g.y^2 = 1`, `g^(2^30) = (-1, 0)` proved by `decide`) and the real `2048`-entry `v2TableA` and `1024`-entry `v2TableB` factor tables, proving inside `G = F[Y]/(Y^2 + 1)` that `orderOf ζ = 2^31`, that all `2^21` line nodes and `2^19` folded nodes are strictly injective, that every butterfly inverse scale is nonzero, and that the resulting concrete `v2Geometry : Geometry M F G` satisfies `RealizesGeometry v2Geometry v2TableA v2TableB` (`v2Geometry_realizes`).
5. End-to-end instantiation of `checkWitnessM_iff_valid`, `extractCoreM_eq_dense_run`, `extractCostM_total_bound`, `fresh_submission_133_bits` and `multi_extraction_safe_below_crossing` over `v2Geometry`, `v2TableA`, `v2TableB`, `log21` and `sampleStatement` (`nonvacuity_check_extractor_security`).

## 6. Where this comes from

All Lean 4.36 modules were compiled one file at a time on `BUILD_HOST` under `BUILD_USER` in an isolated sibling workspace beside the pinned `V2-PIN-1` Lean 4.36 cache, using Lean `4.36.0-rc2` (`b35cb10cf2ce`), Mathlib `9d581dfff2e4`, and `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `lake env lean -j1 -M7000 -DElab.async=false` and zero swap. The pin checker `bash docs/v2-128/pin_check.sh .` passed all 28 checks against `V2-PIN-1` (rewritten verifier ELF `86bd5702...`, `AspisV2/Funs.lean` `d43f8547...`).

All source files live in `docs/v2-128/lean436/Cost/`. Complete redacted compile receipts and `#print axioms` logs (95 audited declarations) are recorded in `docs/v2-128/lean436/Cost/runs.tsv` and `docs/v2-128/lean436/Cost/axioms.tsv`; every declaration audited reports only subsets of `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero `native_decide`. Total wall time across all nine files was `77.68` s, with maximum peak RSS `4,494,112` KiB (`4.29` GiB) and `0` swaps.

| Module | Exit | Wall time (s) | Peak RSS (KiB) | Swaps | SHA-256 prefix |
|---|---:|---:|---:|---:|---|
| `Cost/Monad.lean` | `0` | `2.92` | `3,166,864` | `0` | `12f4e3d4` |
| `Cost/Field.lean` | `0` | `4.58` | `3,201,724` | `0` | `c163bb73` |
| `Cost/Trie.lean` | `0` | `3.60` | `3,195,888` | `0` | `e6204b30` |
| `Cost/Elim.lean` | `0` | `3.39` | `3,173,756` | `0` | `275d5f20` |
| `Cost/Fibre.lean` | `0` | `9.57` | `3,344,176` | `0` | `9d4ebcb7` |
| `Cost/Check.lean` | `0` | `27.69` | `4,494,112` | `0` | `a53ee919` |
| `Cost/Extractor.lean` | `0` | `2.38` | `3,570,012` | `0` | `9496418d` |
| `Cost/Security.lean` | `0` | `9.45` | `3,645,760` | `0` | `4d0ddd61` |
| `Cost/NonVacuity.lean` | `0` | `14.10` | `3,755,692` | `0` | `35774f10` |
