# Independent Referee Report: Lean Pass 15 (`docs/v2-128/LEAN-P15.md`)

**Verdict: ACCEPT (non-vacuity repair and random-oracle campaign privacy verified within stated assumptions A1 to A5; two non-blocking documentation discrepancies logged).**

**Overall V2 security status:** Target not yet established. Lean Pass 15 repairs the Pass 14 vacuity defect and establishes a non-vacuous, machine-checked random-oracle campaign privacy theorem (`campaignPrivacy`, `ownerPrivacy130`, `ownerPrivacy`, `ownerPrivacyMaxN`) at 130.24 bits (`6.209003839650002e-40 < 2^-130`) for `n = k = p = 2^20` payments and `q = 2^96` external oracle queries under explicit modelling assumptions A1 to A5. Establishing overall classical security above 128 bits for the end-to-end Aspis V2 system still requires the missing obligations listed in Section 7: prover code refinement from the pinned Aeneas extraction `AspisV2Prover/Funs.lean` (`4dced9af`) to `Wire.real`, equivalence between the SIMD SHA-256 kernels and the scalar random-oracle specification, a concrete V2 circle `Geometry M F G` satisfying the soundness `Codes` hypotheses, and the remaining verifier, soundness, and on-chain settlement obligations outside this privacy pass.

## 1. Scope, pin verification, and summary of findings

This report audits commit `b94070c05ba` (merged at `b60fbe1c228`, branch `v2-128-lean-ref14`) under pin V2-PIN-1 ([V2-PIN.md](V2-PIN.md)), where the verifier of record is ELF `86bd5702` (`AspisV2/Funs.lean`, `d43f8547`) and the pinned prover extraction is `AspisV2Prover/Funs.lean` (`4dced9af`). Running `bash docs/v2-128/pin_check.sh .` passed all 28 checks with zero failures, and `shasum -a 256 -c lean/P15.sha256` passed all 19 entries.

We evaluated all five referee questions using source inspection across the Lean 4.32 development, the Lean 4.36 soundness closure, and the pinned V2-PIN-1 Rust prover sources, together with independent exact rational recomputation in Python and 21 new machine-checked Lean 4.32 probes in [P15Probe.lean](lean/Referee/P15Probe.lean). No existing proof file was edited.

| ID | Classification | Area and primary reference | Summary |
|---|---|---|---|
| F1 | `NOT AN ISSUE` | Geometry independence (`lean/P14/Measure.lean:2447-2459`, `lean/P15/FreeDisjoint.lean:611`, `lean/P9/Node.lean:31,57-67`, `lean/Referee/P15Probe.lean:94-179`) | `campaignPrivacy` and `RealWitnesses` are independent of `D : Geometry M F G`. `Wire.real` never reads `(w i).1` and hardcodes V2's actual `2^21` circle domain (`g = (2, 1268011823)`). We proved `Valid`, `RealWitnesses`, `campaignPrivacy`, and `ownerPrivacy130` universally over every `D : Geometry M F G`. |
| F2 | `NOT AN ISSUE` | Concrete withdrawal genuineness (`lean/P15/NonVacuity.lean:507-562,1514-1588`, `lean/Referee/P15Probe.lean:189-396`) | `wData` and `wTraceLog` form a genuine nontrivial V2 withdrawal (`fee = 37`, `amount = 100`, `spent = 187`, `change = 50`, `rest = 87`, nonzero 10-limb secret key, full 27-column Poseidon2, Merkle, and copy layout) with non-degenerate `realArith` masking. We also constructed a second distinct valid witness `wTraceLogPerturbed ≠ wTraceLog` for `wPublic` and proved witness indistinguishability within `2 * 2^-130`. |
| F3 | `NOT AN ISSUE` | Coefficient-order repair and prover/soundness consistency (`lean/P6/Free.lean:42-46`, `lean/P14/Attempted.lean:27-46`, `lean/P6/Payment.lean:97`, `lean/Referee/P15Probe.lean:400-513`) | `ValidPayment` was unchanged and always operated in coefficient order. Localising `coeffRelation` and `coeffWitness` in `P14/` fixes Pass 14's order mismatch without changing `Payment.relation` or `Payment.layout`. We proved symbolically in Lean that `P6/Free.lean` matches Rust `is_free_base_cell_24` across all `27,621` non-balancing cells and that `Concrete.row` matches `Variant::S2.row` across all `1,024` indices. |
| F4 | `NOT AN ISSUE` | P11 determinant certificates and guard floors (`lean/P6/Guard.lean:24-70`, `lean/P11/Publication.lean:69-78`, `lean/P12/Fibre.lean:70-88`, `lean/Referee/P15Probe.lean:517-538`) | None of `P11/D.lean`, `P11/Helper.lean`, `P11/Mask.lean`, or `P11/Trace.lean` imports `P6.Free`. `traceMatrix` uses only the 221 `common` rows where `width = 27`, so `27 - width + j = j` held before and after Pass 15. Both guard floors remain unaffected. |
| F5 | `NOT AN ISSUE` | Exact `campaignBound` and referee probes (`lean/P14/Measure.lean:2370-2441`, `lean/P14/Owner.lean:99-363`, `lean/Referee/P14Probe.lean`, `lean/Referee/P15Probe.lean`) | Exact Python `fractions.Fraction` recomputation matches every constant, all ten summands, the enclosure `(620900/10^45, 620901/10^45)`, the 130.242762-bit value, and the sharp threshold `n = 4,962,934`. Both `P14Probe.lean` (17/17 axioms) and `P15Probe.lean` (21/21 axioms) compiled with exit 0 and zero warnings. |
| F6 | `CONFIRMED` | Stale statement snapshot (`docs/v2-128/LEAN-P15.md:146`, `docs/v2-128/lean/P14-statements.txt`, `lean/P14/Audit.lean`) | Non-blocking record discrepancy. `LEAN-P15.md:146` states that `453/453` declarations in `P14/Audit.lean` match `P14-statements.txt`. Independent compilation and diffing shows 18 intermediate `Attempted`/`Joint` declarations intentionally changed from `Payment.relation` to `coeffRelation`, while all four headline theorems (`campaignPrivacy`, `ownerPrivacy130`, `ownerPrivacy`, `ownerPrivacyMaxN`) remain byte-identical. |
| F7 | `CONFIRMED` / `PLAUSIBLE` | Assumptions A1 to A5 precision (`docs/v2-128/LEAN-P15.md:108-112`, `f5w24_prover.rs:450-462,1592-1598`, `f5w24_copy.rs:761-766`) | Non-blocking documentation notes. Assumptions A1 to A5 honestly state the model-to-code boundary and conceal no privacy leak. Two minor points warrant precision: A1 (`LEAN-P15.md:108`) attributes 2-try `Error::Semantic` rejection to `absorb_sample` rather than `sample_f_uniform_row` (`CONFIRMED`), and the pole-handling difference between `honestActOf` and `build_copy_helper_f5w24` (event probability `< 2^-147`) sits inside the prover-refinement obligation A5 (`PLAUSIBLE`). |

## 2. Key Question 1: `probeGeometry` versus the actual V2 circle domain

A central concern in reviewing Pass 15 is that [NonVacuity.lean](lean/P15/NonVacuity.lean) instantiates `wWitness` over `V2.Referee.Sound.probeGeometry` ([SoundGeometry.lean](lean/Referee/SoundGeometry.lean#L699)), a synthetic geometry built in an earlier referee pass rather than V2's concrete `2^21`-leaf circle domain. We inspected how `Geometry M F G` enters both the theorem statements and the real campaign execution `Wire.real`.

First, none of the four headline theorems (`campaignPrivacy` in [Measure.lean](lean/P14/Measure.lean#L2447-L2459), `ownerPrivacy130`, `ownerPrivacy`, and `ownerPrivacyMaxN` in [Owner.lean](lean/P14/Owner.lean#L334-L363)) is quantified over `Geometry M F G` or `Codes D`. Instead, `D : Geometry M F G` appears exclusively as the first projection `(w i).1` of each sigma witness `Online.Witness (statement (family i))` ([Report.lean](lean/P12/Report.lean#L25-L27)).

Second, `Wire.real` never reads `(w i).1`. Tracing `Wire.real` ([Owner.lean](lean/P12/Owner.lean#L53)) through `instantiate` ([Campaign.lean](lean/P12/Campaign.lean#L22-L25)) shows that each payment depends only on `request (w i)`, which retains `a.bytes` and `(w i).2.2.2 : Online.Arithmetic` while discarding both the geometry `(w i).1` and the trial family `(w i).2.2.1`. All domain points evaluated inside `Wire.real`, `realArith`, `renderPayment`, and `Trial.model` are hardcoded directly through `Trial.Domain.node` ([Node.lean](lean/P9/Node.lean#L31-L67)), which fixes `N = 2^21 = 2,097,152` leaves, `21` queries, generator `g = (2, 1268011823)`, exponent `128 + 512 * rev 21 u`, and line node `2 * x_u^2 - 1`. Cross-checking the pinned Rust tree confirms exact agreement with `domain.rs:48-92` (`FIBRE_COUNT = 1 << 21`, `rev18` shifting a 32-bit bit-reversal by `11`, `g = CM31(2, 1268011823)`, `g.pow(128 + 512 * rev18(u))`, and `line_node(u) = 2 * x_u^2 - 1`).

Third, `D` enters `ValidTrace (Payment.relation a.statement D)` solely through the ring homomorphism `D.b : M →+* F` in `Payment.ordered` ([Payment.lean](lean/P6/Payment.lean#L85-L89)). Because `M = ZMod (2^31 - 1)` is a prime field, every ring homomorphism `M →+* F` agrees pointwise with `algebraMap M F` ([FreeDisjoint.lean](lean/P15/FreeDisjoint.lean#L611-L613)). Consequently, `Payment.relation s D₁` and `Payment.relation s D₂` are equal for every pair of geometries `D₁, D₂ : Geometry M F G`.

In [P15Probe.lean](lean/Referee/P15Probe.lean#L94-L185), we proved these properties formally:

- `p15_ordered_indep_geometry` and `p15_relation_indep_geometry` prove `Payment.ordered D₁ = Payment.ordered D₂` and `Payment.relation s D₁ = Payment.relation s D₂` for all `D₁, D₂ : Geometry M F G`.
- `p15_wTraceLog_valid_any_geometry` and `p15_realWitnesses_any_geometry` lift `wTraceLog` and `RealWitnesses` from `probeGeometry` to an arbitrary `D : Geometry M F G` via `wWitnessFor D e`.
- `p15_real_indep_geometry` proves `Wire.real e wFamily (wWitnessFor D₁ e) t = Wire.real e wFamily (wWitnessFor D₂ e) t` for every adaptive client `t`.
- `p15_campaignPrivacy_any_geometry` and `p15_ownerPrivacy130_any_geometry` instantiate `campaignPrivacy` and `ownerPrivacy130` universally over all `D : Geometry M F G`.
- `p15_v2_domain_constants` verifies `N = 2^21` and `Trial.Domain.g = (2, 1268011823)`.

Therefore, replacing `probeGeometry` with a concrete V2 circle geometry matching the soundness model cannot invalidate `RealWitnesses` or reintroduce vacuity into the privacy theorems. As a separate observation on soundness instantiation, `probeGeometry` remains the only concrete `Geometry M F G` currently constructed in `lean/`, `lean436/`, or `refine/`; constructing the concrete V2 circle `Geometry M F G` satisfying `Codes` remains an open soundness obligation rather than a privacy defect.

## 3. Key Question 2: Genuineness of the concrete withdrawal witness

We examined `wData`, `wTraceRaw`, `wTraceLog`, and `wWitness` in [NonVacuity.lean](lean/P15/NonVacuity.lean#L430-L595,L1460-L1588) to verify whether the non-vacuity witness represents a genuine V2 payment or a degenerate trace.

The public statement `wData` specifies a nontrivial withdrawal (`transfer = false`, `asset = 1`, `fee = 37`, `amount = 100`, `change = 50`, `spent = 187`, `rest = 87`, proving `Payment.validPublic wData`). Conservation equations hold explicitly on rows 1014 and 1015 (`187 - 100 - 87 = 0` and `87 - 50 - 37 = 0`), backed by 30-bit binary decompositions across rows 1008 to 1016, 1020, and 1022. The base trace `wTraceLog` populates the full 27-column by 1,024-row layout: a nonzero 10-limb secret key `wSk` (`7, 8, ..., 16`) absorbed in block 0, full width-24 Plonky3 Poseidon2 (`R_F = 8`, `R_P = 22`, exact round constants, degree-5 S-boxes, and quadratic partial-round auxiliary columns 24 to 26 on local rows 2 to 5) across all 57 blocks, a 24-level spent-note Merkle path, a 20-level append path, all 133 copy edges, and inactive-row column balancing in row 1023 (`wTraceCoeff_normal`).

The witness masks are non-degenerate. `wWitness` supplies `realArith`, which injects the full 8,250-coordinate `M31` free-cell noise (`Concrete.freeMap`) together with balanced `F`-valued helper and mask polynomials (`2,378 + 280` coordinates), paired with `honestActOf` for the 207 active LogUp copy-helper rows of `H1` and `H2`. In [P15Probe.lean](lean/Referee/P15Probe.lean#L189-L396,L542-L654), we established four additional checks:

1. `p15_withdrawal_nontrivial` verifies the withdrawal fields, conservation arithmetic, and nonzero secret-key limb `wSk 0 = 7`.
2. `p15_validPayment_nonzero_mask_and_pole` evaluates `ValidPayment` on `coeffWitness wTraceLog` at both a nonzero mask vector (`probeMaskVec`, proving `Concrete.freeMap probeMaskVec ≠ 0`) and a LogUp denominator pole challenge `z = ((0, 0), (0, 0))`.
3. `p15_two_distinct_witnesses_indistinguishable` builds a second distinct valid logical-order witness `wTraceLogPerturbed ≠ wTraceLog` for the same public withdrawal `wPublic`, proves `Valid`, `normal`, and `RealWitnesses` for both universally over `D`, and derives `Close (real ... (wWitnessFor D e) t) (real ... (wWitnessPerturbed D e) t) (2 * dy 130)` over `2^20` payments.
4. `p15_validPayment_rejects_constrained_perturbation` adds `1` to the single constrained cell `(row 0, col 0)` of `coeffWitness wTraceLog` and proves `¬ ValidPayment`, demonstrating that `ValidPayment` is genuinely sensitive to constrained-cell corruption rather than tautological.

For completeness, we note benign synthetic simplifications in `NonVacuity.lean`: `appendIndex = 0` (empty tree), zero Merkle direction bits and zero sibling digests (making occupancy row 1017 have `bit = 0`, while row 1018 is necessarily `0` for withdrawals), constant `wAddrOne` addresses, a dummy zero `(w i).2.2.1` trial-family field (unused by `Wire.real` and `RealWitnesses`), and a `Unit`-indexed single-payment family. None of these compromises the validity or non-vacuity of the payment witness.

## 4. Key Question 3: Coefficient-order repair, pinned prover, and soundness

In Pass 14, `P6/Free.lean:42` placed `Concrete.col` in leading columns `0 .. width - 1` instead of trailing columns `27 - width .. 26`, and `P14/` fed logical-row-order witnesses `(w i).2.1.1` directly into `ValidPayment` and `IsRealMasked`, which expect coefficient order. Pass 15 repaired both defects.

First, `ValidPayment` ([Causal.lean](lean/P14/Causal.lean#L34-L38)) was not altered: it always tested `Payment.rows` and `Payment.sums` on a coefficient-order trace `t`, matching `Concrete.freeMap`, `Concrete.full`, `P12/Leaves`, and `realArith`. Pass 15 added `coeffRelation`, `coeffWitness = IOP.unpermute Payment.perm`, and `toCoeffTrace` locally in [Attempted.lean](lean/P14/Attempted.lean#L27-L46) and updated `RealWitnesses` ([Inject.lean](lean/P14/Inject.lean#L90-L93)) to convert `(w i).2.1.1` via `coeffWitness` before checking `IsRealMasked` and `ValidPayment`. In [P15Probe.lean](lean/Referee/P15Probe.lean#L400-L426), `p15_coeffRelation_iff_relation` and `p15_coeffWitness_invol` verify that `Valid (coeffRelation s D) (coeffWitness t) ↔ Valid (Payment.relation s D) t` and that `coeffWitness` is an involution.

Second, we checked this layout directly against the pinned V2-PIN-1 Rust prover (`f5w24_trace.rs:427-521`, `transport.rs:4-23`, `f5w24_prover.rs:1525-1539`, and `AspisV2Prover/Funs.lean` `4dced9af`) and [f5h_privacy.py](f5h_privacy.py). In `f5w24_prover.rs:1525-1539`, `apply_hiding_noise_24` fills every `is_free_base_cell_24(row, col)` cell for `row < 1023` in logical row order, places the inactive-row column balance in `row = 1023`, and then converts each column to coefficient order via `Variant::S2.coefficients`, indexing `rows[Variant::S2.row(j)]` with `TAU = [3, 4, 2, 0, 1]`. Because adding uniform `M31` noise to a balanced base trace induces the exact same uniform distribution on free cells and row 1023 as overwriting those cells and re-balancing, `realTrace (coeffWitness tLog) x act` matches the prover's base-trace distribution identically. In [P15Probe.lean](lean/Referee/P15Probe.lean#L430-L513), we proved two exhaustive symbolic correspondences directly in Lean:

- `p15_free_cells_match_rust` proves across all `1023 × 27 = 27,621` non-balancing cells that `rustFree24 r c` (translated verbatim from `f5w24_trace.rs:427-451`) equals `decide (27 - Concrete.width (r / 16) (r % 16) ≤ c)`, while row `1023` contributes all `27` balancing cells.
- `p15_s2_row_matches_concrete` proves across all `1,024` indices that `rustS2Row j` (translated verbatim from `transport.rs:4,13`) equals `V2.ZK.Concrete.row j`, is an involution, and fixes `1023`.

Third, the soundness side describes the exact same relation as before Pass 15. `Payment.relation`, `Payment.air`, `Payment.layout`, `Sound/Extraction.lean`, `lean436/Sound/Extraction.lean`, and all `refine/` files were untouched in their definitions and theorem statements. `p15_rowLayout_preserved` verifies `Payment.layout` unchanged, and running `python3 docs/v2-128/lean436/check_statements.py` independently confirmed that all `175` ported Lean 4.36 modules (`965` definitions, `1,071` theorems, `21` instances) remain byte-identical to Lean 4.32.

## 5. Key Question 4: P11 determinant certificates and guard probability floors

We audited the four P11 determinant certificates ([D.lean](lean/P11/D.lean) of order 319, [Helper.lean](lean/P11/Helper.lean) of order 209, [Mask.lean](lean/P11/Mask.lean) of order 91, and [Trace.lean](lean/P11/Trace.lean) of order 119) together with [P6/Guard.lean](lean/P6/Guard.lean), [P11/Guard.lean](lean/P11/Guard.lean), [P11/Publication.lean](lean/P11/Publication.lean), and [P12/Fibre.lean](lean/P12/Fibre.lean).

None of the four certificate modules imports `P6.Free`. The `(H1, H2, D)` minors (`319`, `209`, `91`) concern the helper and mask matrices (`maskMatrix`, `helperMatrix`, `maskW`) and never reference base-column placement. The base-trace minor (`119`) acts on `traceMatrix` ([Matrices.lean](lean/P5/Matrices.lean#L104-L107)), whose `221` columns are indexed by `Concrete.common`. In [P15Probe.lean](lean/Referee/P15Probe.lean#L517-L538), `p15_common_rows_width_27` verifies that every one of those 221 `common` rows has `Concrete.width = 27`, on which leading indexing `j` and trailing indexing `27 - 27 + j` coincide identically. Likewise, `P6/Guard.lean:24-70` (`tracePass`) uses `Concrete.freeCommon`, which covers only those 221 common rows.

Accordingly, Pass 15's audit is confirmed: neither the P5/P10 base guard pass floor (`> 0.9387089`, 8-attempt exhaustion `< 1.992e-13`) nor the P11/P12 strict-rank guard bound (`Trial.Four.cost < 897443 / 10000000`, pass floor `> 0.9102557`, 8-attempt exhaustion `< 4.208e-9`, geometric sum `1.098592318...`, checked in `p15_four_cost_bounds`) ever depended on the erroneous Pass 14 `Concrete.col` map. Only the full-set runtime check on non-common rows in `P11/Guard.lean:26` (`range ((full p).comp freeMap)`) was misaligned before Pass 15, and it now agrees with Rust `trace_guard_w24` (`f5w24_rank.rs:452-472`) on all 8,250 free coordinates.

## 6. Key Question 5: Exact `campaignBound`, probes, and audit of assumptions A1 to A5

### 6.1 Independent exact rational recomputation of `campaignBound`

Using exact Python `fractions.Fraction` arithmetic on the Lean definitions in [Erasure.lean](lean/P4/Erasure.lean#L70), [Rate.lean](lean/P5/Rate.lean#L6-L10), [Numerics.lean](lean/P11/Numerics.lean#L10-L18), [Fibre.lean](lean/P12/Fibre.lean#L70-L73), [Measure.lean](lean/P14/Measure.lean#L2370-L2441), and [Owner.lean](lean/P14/Owner.lean#L99-L363), we recomputed every term at the owner operating point `n = k = p = 2^20`, `q = 2^96`:

- **Proved constants (verified exact):** `internal = 151,520,064`, `N = 2^21 = 2,097,152`, `r = 79,228,162,514,264,619,069,956,161,536`, `Strict.limit = 79,228,162,514,264,900,544,932,872,192`, `Trial.Four.cost = 0.089744230644080...` (strictly inside `[188190/(2^21-20) + 15870/(2^31-1), 897443/10^7)`), and `∑_{i=0}^7 (Trial.Four.cost)^i = 1.098592318178668...`.

| Term | Exact Lean expression | Value at `n = k = p = 2^20, q = 2^96` | Share |
|---|---|---:|---:|
| `B3` | `491 * (∑_{i=0}^7 Trial.Four.cost^i) * n * r / 2^256` | `3.870068544696e-40` | `62.330%` |
| `nC` | `n * Secret.cost internal 200 (Strict.limit n q k p) 2^256` | `1.434929627469e-40` | `23.110%` |
| `B2` | `126 * n * r / 2^256` | `9.040056653052e-41` | `14.560%` |
| `B1` | `(n * internal)^2 / 2^256` | `2.180023758938e-49` | `< 0.001%` |
| `nL` | `n * Strict.loss` | `2.791696911107e-61` | `< 0.001%` |
| `B4b`, `B4e` | `2 * n * 24 * (N/2) * r^2 / 2^512`, `r^2 * n * 24 * N / 2^512` | `2.470827642945e-83` each | `< 0.001%` |
| `B4a` | `n * 24 * (N/2) * r^2 / 2^512` | `1.235413821472e-83` | `< 0.001%` |
| `B4d` | `n * 24 * N * r * (n * internal) / 2^512` | `4.954877548550e-98` | `< 0.001%` |
| `B4c` | `n * 24 * (N - 1) * r / 2^512` | `3.118621442618e-112` | `< 0.001%` |
| **Total** | `campaignBound (2^20) (2^96) (2^20) (2^20)` | **`6.209003839650002e-40`** | **`100.000%`** |

Every numeric claim in [LEAN-P15.md](LEAN-P15.md#L80-L85) checks out identically in exact rational arithmetic:

- Enclosure: `620900 / 10^45 < campaignBound(2^20, 2^96, 2^20, 2^20) < 620901 / 10^45`.
- Bit security: `2^-131 < campaignBound(2^20, 2^96, 2^20, 2^20) < 2^-130`, numerically `130.242762` bits (a factor `4.733023` below `2^-128`).
- Sharp `2^-128` threshold: both with `k = p = 2^20` fixed and along the diagonal `n = k = p`, `campaignBound(4,962,934) = 2.938735609276e-39 < 2^-128 = 2.938735877056e-39 < campaignBound(4,962,935) = 2.938736201412e-39`.

### 6.2 Audit of modelling assumptions A1 to A5 and minor findings F6 and F7

We compared assumptions A1 to A5 ([LEAN-P15.md](LEAN-P15.md#L108-L112)) against the pinned V2-PIN-1 Rust prover (`f5w24_prover.rs`, `f5w24_trace.rs`, `f5w24_copy.rs`, `f5w24_one_tx.rs`, `f5w24_rank.rs`). The five assumptions honestly cover the model-to-code boundary and conceal no silent witness leak in the random-oracle model. In particular, `build_certificate_and_hints_f5` (`f5w24_one_tx.rs:1003-1018`) is a deterministic public post-processor of `(public, prefix_with_nodes, hash)` taking no private witness inputs, and `prove_f5w24_with_master_seed` (`f5w24_prover.rs:1848-1860`) domain-separates retry seeds from `fixture_secret`.

We record two minor, non-blocking findings:

1. **Finding F6 (`CONFIRMED`, stale statement snapshot):** [LEAN-P15.md](LEAN-P15.md#L146) reports `453/453 match P14-statements.txt` for `lean/P14/Audit.lean`. Independently compiling `P14/Audit.lean` and diffing its output against committed [P14-statements.txt](lean/P14-statements.txt) yields 199 diff lines across 18 intermediate declarations in `P14/Attempted.lean` and `P14/Hybrid.lean` (`stopped8`, `projected8`, `report8`, `conditional8`, `masked8`, `realFamily_eq`, `report8_deepAgree`, `report8_eq_of_w8_eq`, `emit_realFamily_eq`, `observe8_cases`, `realArith_matches_report8`, `report8_congr_disclosed`, `report8_indep_unopened_salt`, `report8_indep_undisclosed_child`, `report8_indep_nonwin_root`, `report8Skip`, `report8Skip_indep_hashAt`, `report8_two_outcomes`), whose `ValidTrace` parameter intentionally moved from `Payment.relation` / `Trial.Family` to `coeffRelation` / `CoeffFamily`. All four headline theorems (`campaignPrivacy`, `ownerPrivacy130`, `ownerPrivacy`, `ownerPrivacyMaxN`) are byte-identical to `P14-statements.txt`, and all 453 declarations depend only on standard axioms. Refreshing `P14-statements.txt` in a follow-up cleanup commit will align the snapshot with Pass 15.
2. **Finding F7 (`CONFIRMED` citation slip in A1; `PLAUSIBLE` pole-handling note under A5):** Assumption A1 ([LEAN-P15.md](LEAN-P15.md#L108)) cites "2-try `absorb_sample` rejection" as an instance of `Error::Semantic`. In `f5w24_prover.rs:1592-1598`, `absorb_sample` calls `ordinary_sample_f`, which never rejects modulo record framing; the 2-try rejection sampler returning `Err(Error::Semantic)` is `sample_f_uniform_row` (`f5w24_prover.rs:450-462`, called by `derive_f5_column`). Separately, on a LogUp denominator pole (`pd = 0`), `build_copy_helper_f5w24` (`f5w24_copy.rs:761-766`) omits the `1/pd` and `1/cd` terms for that edge (preserving zero sum on valid traces), whereas `honestActOf` ([FreeDisjoint.lean](lean/P15/FreeDisjoint.lean#L679-L694)) assigns the negative partial sum to a chosen pole row `k₀`. Under uniform random `χ ∈ F`, the pole event occurs with probability at most `133 / |F| < 2^-147`, and this discrepancy sits naturally inside the prover-refinement obligation A5.

### 6.3 Adversarial negative probes

In [P15Probe.lean](lean/Referee/P15Probe.lean#L542-L654), we also confirmed non-vacuously on the concrete withdrawal witness family that `RealWitnesses` rejects both `leakArith` (`p15_rejects_leak_on_concrete_withdrawal`) and `bodyLeakArith` (`p15_rejects_bodyLeak_on_concrete_withdrawal`), alongside `p15_validPayment_rejects_constrained_perturbation`.

## 7. Independent measured build receipts and open obligations

All Lean 4.32 compilations ran on `BUILD_HOST` under `BUILD_USER` in a new isolated sibling workspace beside the Pass 15 cache (leaving all prepared trees, Pass 15 caches, and simulator keys untouched). Every module compiled in its own single-file capped scope (`systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, `lean -j1 -M6144`, toolchain `leanprover/lean4:v4.32.0`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`, git base revision `b60fbe1c228`).

| Target | Source SHA-256 (prefix) | Exit | Measured wall (s) | Measured peak RSS (KiB) | Measured swap | Warnings | `#print axioms` audit |
|---|---|---:|---:|---:|---:|---:|---|
| `lean/Referee/P15Probe.lean` | `ed852b68343a` | 0 | 29.85 | 5,901,032 | 0 | 0 | 21/21 standard only (`propext`, `Classical.choice`, `Quot.sound`) |
| `lean/Referee/P14Probe.lean` | `d047167534a7` | 0 | 6.96 | 4,070,760 | 0 | 0 | 17/17 standard only (`propext`, `Classical.choice`, `Quot.sound`) |
| `lean/P15/FreeDisjoint.lean` | `ffe2f734dfa1` | 0 | 15.61 | 4,362,480 | 0 | 0 | 4/4 standard only (`propext`, `Classical.choice`, `Quot.sound`) |
| `lean/P15/NonVacuity.lean` | `419eddb04083` | 0 | 39.29 | 3,945,412 | 0 | 0 | 9/9 standard only (`propext`, `Classical.choice`, `Quot.sound`) |
| `lean/P14/Audit.lean` | `a92a2a0c8523` | 0 | 2.45 | 3,543,320 | 0 | 0 | 453/453 standard/zero only (`451` standard, `2` zero-axiom; 4/4 headline theorems match `P14-statements.txt`; 18 intermediate signatures updated per F6) |

**Missing obligations before claiming >128-bit classical security for Aspis V2:**
1. Prover code refinement linking `AspisV2Prover/Funs.lean` (`4dced9af`) to `Wire.real`, discharging Assumptions A1 to A5 (including SIMD SHA-256 kernel equivalence to scalar SHA-256 and caller-level entropy/nonce discipline).
2. Construction of a concrete V2 circle `Geometry M F G` satisfying `Codes` to instantiate the soundness theorem on the actual `2^21` circle domain without relying on `probeGeometry`.
3. Completion of the remaining verifier, soundness, and single-transaction on-chain settlement verification obligations outside this privacy pass.
4. Refreshing `docs/v2-128/lean/P14-statements.txt` (F6) and correcting the `absorb_sample` citation in A1 to `sample_f_uniform_row` (F7) in a subsequent cleanup pass.
