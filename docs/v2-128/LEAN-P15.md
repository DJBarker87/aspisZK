# Non-vacuous campaign privacy and trailing free-column repair (Pass 15)

> **Refereed (19 Dec 2026, REFEREE-LEAN-P15): ACCEPT within modelling assumptions A1-A5.** The referee proved the premises satisfiable for every geometry (campaignPrivacy is not quantified over Geometry; Wire.real evaluates V2's 2^21 circle domain directly), that the example is a genuine withdrawal with nonzero masks (and a second distinct valid witness), that the free-column map and row order match the pinned prover over all 27,621 non-balancing cells, and recomputed 130.242762 bits exactly. Open documentation items: F6 (18 intermediate signatures changed to coeffRelation; P14-statements.txt needs refreshing; the 4 headline statements are byte-identical) and F7 (A1 cites absorb_sample instead of sample_f_uniform_row; pole handling belongs under A5).


In Pass 15, I repaired the column-placement defect in [Free.lean](lean/P6/Free.lean) and the row-order mismatch in Pass 14 that had made the campaign privacy witness predicate unsatisfiable. Every affected module in the Lean 4.32 privacy stack (`P6` through `P14`, 281 compiled targets), the Lean 4.36 soundness closure (`lean436`, 10 targets), and the Lean 4.36 verifier refinement closure (`refine`, 218 targets) now compiles with zero `sorry`, zero `native_decide`, zero swap, and only the three standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). Every headline statement of `campaignPrivacy`, `ownerPrivacy130`, `ownerPrivacy`, and `ownerPrivacyMaxN` is unchanged, so at campaign parameters \(n = k = p = 2^{20}\) and \(q = 2^{96}\) the proved total variation bound between the real adaptive campaign (`Wire.real`) and the witness-independent lazy simulator (`Wire.interact`) remains `campaignBound (2^20) (2^96) (2^20) (2^20)`, enclosed between \(620900 / 10^{45}\) and \(620901 / 10^{45}\) (approximately \(6.209003839650002 \cdot 10^{-40}\), or 130.242762 bits, with sharp \(2^{-128}\) payment-count threshold \(n = 4{,}962{,}934\)). In [FreeDisjoint.lean](lean/P15/FreeDisjoint.lean) and [NonVacuity.lean](lean/P15/NonVacuity.lean), I constructed a concrete nontrivial withdrawal payment over a concrete `Codes`-satisfying Circle STARK geometry, proved that `RealWitnesses` (`IsRealMasked` and `ValidPayment`) holds for this witness, and instantiated all four headline privacy theorems at it.

**Target not yet established.** Overall classical security above 128 bits without grinding for Aspis V2 verification and pool settlement in one Solana transaction within 1,300,000 CU is not yet established. What Pass 15 establishes (proved) is a non-vacuous, machine-checked campaign privacy bound inside the Lean random-oracle model `Wire.real` against `Wire.interact`, under the explicit modelling assumptions listed below. The missing obligations for overall system security remain a Lean refinement proof connecting the pinned V2-PIN-1 prover (`AspisV2Prover/Funs.lean`, SHA-256 `4dced9af`) to `Wire.real`, closure of the five model-to-prover departures below, end-to-end refinement of the rewritten verifier ELF (`86bd5702`, `AspisV2/Funs.lean` `d43f8547`) and pool settlement ELF (`a0f5175f`) to the soundness model, verifier acceptance of simulated proofs, executable soundness and concrete extraction cost bounds, unification of the Lean 4.32 privacy tree with the Lean 4.36 soundness tree, and SHA-256 collision accounting outside the random-oracle idealisation.

## Root causes repaired in Pass 15

Two independent defects caused `ValidPayment` and `RealWitnesses` to be uninhabited in Pass 14.

### Defect 1: leading versus trailing free columns in `Concrete.col`

Each base trace has 27 columns (`state[0..24]` and `aux[0..3]`) over 1,024 logical rows (64 blocks of 16 rows). For a row with `width b i` relation-free cells, the pinned V2-PIN-1 prover (`is_free_base_cell_24` in [f5h_privacy.py](f5h_privacy.py) lines 34 to 58 and `AspisV2Prover/Funs.lean` lines 16673 to 16733) marks the trailing columns `27 - width b i .. 26` as free, leaving the constrained Poseidon state, Merkle path, and block-63 arithmetic cells in columns `0 .. 27 - width b i - 1`. In Pass 6, `Concrete.col` at line 42 of [Free.lean](lean/P6/Free.lean) was instead written as `⟨x.2.val, x.2.isLt.trans_le (widthCap _ _)⟩`, which mapped every free coordinate to the leading columns `0 .. width b i - 1`. Adding a unit vector on coordinate `⟨(0, 0), 0⟩` perturbed column `0` of logical row `0` and shifted lane 7 of `Payment.rows` by `1 : F` for every witness, making `ValidPayment` unconditionally false.

I replaced `Concrete.col` identically in [lean/P6/Free.lean](lean/P6/Free.lean) and [lean436/P6/Free.lean](lean436/P6/Free.lean) with `⟨27 - width x.1.1 x.1.2 + x.2.val, ...⟩`, updated the injectivity proof `Concrete.independent` in both files, updated the `rfl` column-equality step in `freeCommon` in [lean/P6/Noise.lean](lean/P6/Noise.lean) and [lean436/P6/Noise.lean](lean436/P6/Noise.lean), and updated the single witness coordinate in `freeMapNonzero` in [Instance.lean](lean/P14/Instance.lean) line 280 from column `0` to column `24`. Both copies of `P6/Free.lean` now share SHA-256 `7974519c904e3b5d6c89e45116e664e60bfd618f80c05cc237971f264b4ccd10`.

### Defect 2: logical row order versus coefficient row order in Pass 14

Constructing a concrete witness after repairing `Concrete.col` uncovered a second independent vacuity bug inside Pass 14. In `Sound/Extraction.lean` and [P6/Payment.lean](lean/P6/Payment.lean) lines 85 to 93, `Payment.relation s D` reads a trace `a : IOP.Witness M` in logical row order through `ordered D a j i = D.b (a j (perm.symm i))`, so a witness `v : ValidTrace (Payment.relation s D)` stored inside `Online.Witness` (`P11/Online.lean`) holds row `r` at `Payment.number.symm r`. By contrast, `Concrete.freeMap`, `Concrete.full`, `P12/Leaves`, `realArith`, and `ValidPayment` index rows in coefficient order (`IOP.unpermute Payment.perm`), because `Payment.base` evaluates `t c (Payment.perm (Payment.number.symm r))`. Pass 14 passed the logical-order trace `(w i).2.1.1` directly to `ValidPayment` and `IsRealMasked`, which required a single trace to satisfy the payment AIR in both logical order and bit-reversed coefficient order simultaneously (impossible even at `swapDigits 49 = 112`).

I resolved this mismatch locally inside Pass 14 without modifying any file in `P4` or `P8` through `P13`. In [Attempted.lean](lean/P14/Attempted.lean) lines 27 to 65, I defined the coefficient-order relation `coeffRelation s D`, the involutive conversion `coeffWitness t := IOP.unpermute Payment.perm t`, and `toCoeffTrace : ValidTrace (Payment.relation s D) → ValidTrace (coeffRelation s D)`. In [Inject.lean](lean/P14/Inject.lean), `RealWitnesses` now applies `IsRealMasked` and `ValidPayment` to `coeffWitness (w i).2.1.1`, and [Match.lean](lean/P14/Match.lean), [Hybrid.lean](lean/P14/Hybrid.lean), [Measure.lean](lean/P14/Measure.lean), and [Owner.lean](lean/P14/Owner.lean) pass `toCoeffTrace (w i).2.1` to the coefficient-order `observe8` bundle. Because `Online.Witness`, `Wire.real`, `Wire.interact`, and the type signature of `RealWitnesses` did not change, every headline statement in Pass 14 remained identical.

## Column-map audit across all privacy, rank, and soundness files

I audited every privacy, noise, rank-certificate, soundness, and verifier-refinement file to determine which column map each assumes and whether any earlier result was affected by the Pass 6 bug.

| Component and location | Column map assumed | Affected by old `Concrete.col`? | Status after Pass 15 |
|---|---|---|---|
| Prover overlay `is_free_base_cell_24` ([f5h_privacy.py](f5h_privacy.py) L34-58; `AspisV2Prover/Funs.lean` L16673-16733) | Trailing columns `27 - width .. 26` for `row < 1023`, all 27 cols at `row = 1023` | Reference implementation | Matches fixed `Concrete.col` on all \(1024 \times 27\) cells |
| Prover trace guard `trace_guard_w24` ([f5h_privacy.py](f5h_privacy.py) L186-269; [bincu_gaff.py](bincu_gaff.py) L2493-2568) | Same `is_free_base_cell_24` trailing columns | Reference implementation | Matches fixed `Concrete.freeMap` |
| Prover joint rank overlay [v2_private_rank.py](v2_private_rank.py) L1-48 | None (operates only on `(H1, H2, D)` \(600 \times 3072\) \(F\)-linear matrix) | No | Unaffected |
| [P6/Free.lean](lean/P6/Free.lean) L42 and [lean436/P6/Free.lean](lean436/P6/Free.lean) L42 | Previously leading `0 .. width - 1` | Yes (root cause of F1) | Fixed to trailing `27 - width + x.2.val`; both copies byte-identical |
| [P6/Noise.lean](lean/P6/Noise.lean) and [lean436/P6/Noise.lean](lean436/P6/Noise.lean) | `freeCommon` uses only the 221 `common` rows (`width = 27`, where `0..26` equals `27-27..26`); `balanced` is column-independent | Proof of `freeCommon` used `rfl`; mathematical content held on common rows | Proof updated (`rw [a]; omega`); `balanced` and `freeCommon` statements unchanged |
| [P6/Guard.lean](lean/P6/Guard.lean) L24-78 | Proves `tracePass` and `traceDim` strictly via `freeCommon` (221 common rows) | No (sufficient condition depended only on `width = 27` rows) | Recompiled cleanly, zero edits |
| Pass 11 determinant certificates `D` (319, [P11/D.lean](lean/P11/D.lean)), `Helper` (209, [P11/Helper.lean](lean/P11/Helper.lean)), `Mask` (91, [P11/Mask.lean](lean/P11/Mask.lean)) | None (polynomial evaluations of `(H1, H2, D)` and mask over \(F\) and \(G\); do not import `P6.Free`) | No (all three certificates were already about the right matrices) | Untouched; `P11.sha256` passes unchanged |
| Pass 11 trace determinant certificate `Trace` (119, [P11/Trace.lean](lean/P11/Trace.lean)) | Indexes `columns` strictly inside the 221 `common` rows (`Fin 221`, `width = 27`; does not import `P6.Free`) | No (119-row minor was already over the right common columns) | Untouched; `P11.sha256` passes unchanged |
| Pass 11 rank guard [P11/Guard.lean](lean/P11/Guard.lean) L26 and probability floor (`> 0.9387`, failure `< 1.992e-13`) | Guard evaluates `finrank M (range ((full p).comp freeMap))` over all 8,250 free coordinates; probability lower bound comes via `P6/Guard.lean` (`tracePass`) from the 221 common rows | Lower bound was unaffected; runtime acceptance region on non-common rows differed from `trace_guard_w24` before the fix | Recompiled cleanly; runtime check now matches `trace_guard_w24` on all 8,250 coordinates |
| Pass 12 and Pass 13 (`lean/P12/*`, `lean/P13/*`) | Treat `freeMap` abstractly through `Trial.Attempt` and `Online.Witness` | No source impact; `P12.Audit` and `P13.Audit` recompile cleanly | 100% recompiled cleanly, zero edits |
| Pass 14 (`lean/P14/*`) | `Instance.lean:280` (`freeMapNonzero`) referenced col `0`; `Causal.lean:34` (`ValidPayment`) evaluates `Payment.rows` on `freeMap x + t` | Yes (caused F1 vacuity; also had logical-vs-coeff row-order bug) | Both fixed; `P14-statements.txt` refreshed from `P14.Audit` (4/4 headline theorems byte-identical, 18 intermediate signatures updated to `coeffRelation`) |
| Lean 4.36 soundness closure (`lean436/`, 10 affected modules through `SoundAudit.lean`) | Imports `P6.Free` only for shared domain/row utilities (`inactive`, `swapDigits`); no soundness theorem mentions `Concrete.col` or `freeMap` | No statement or proof change beyond `P6/Free` and `P6/Noise` | All 10 recompiled cleanly; `check_statements.py` confirms 965 defs, 1,071 theorems, 21 instances byte-identical |
| Lean 4.36 verifier refinement (`refine/`, 218 affected targets of 279 in `port436-runs.tsv`, linked via `Word.lean -> P10.Merkle`) | No refinement module mentions `Concrete.col` or `freeMap` | No statement or proof change | All 218 recompiled cleanly against rebuilt `lean436` `.olean`s and pinned `AspisV2/Funs.olean`, zero edits |

In particular, none of the four kernel-checked Pass 11 determinant certificates (`319`, `119`, `209`, `91`) and none of the Pass 11 guard probability bounds (`> 0.9387` single-attempt pass probability and `< 1.992e-13` 8-attempt exhaustion bound) were about the wrong columns. Only the runtime non-common-row acceptance predicate in `P11/Guard.lean:26`, the witness coordinate in `P14/Instance.lean:280`, and `P14`'s `ValidPayment` predicate depended on `Concrete.col` outside the 221 common rows.

## Unweakened headline statements and exact campaign bound

Compiling [P14/Audit.lean](lean/P14/Audit.lean) after the Pass 15 repairs leaves all four headline theorems byte-identical to the Pass 14 snapshot while updating 18 intermediate `Attempted`/`Joint` declarations from `Payment.relation`/`Trial.Family` to `coeffRelation`/`CoeffFamily`; [P14-statements.txt](lean/P14-statements.txt) has been refreshed from `P14/Audit.lean` so all 453 checked declarations match with zero diff. None of the four headline theorems in namespace `V2.ZK.Campaign.Seeded.Online.Wire.Joint` gained any new premise, narrowed the adaptive `Client I V n r` distinguisher class, altered the witness-independent lazy simulator `Wire.interact`, or weakened the bound:

```lean
theorem campaignPrivacy {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2 ^ 28 * p)
    (hreal : RealWitnesses e family w actOf) :
    Close (real e family w t) (interact e family t start) (campaignBound n q k p)

theorem ownerPrivacy130 {I V : Type} {r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V (2 ^ 20) r)
    (queries : r ≤ 2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20)
    (hreal : RealWitnesses e family w actOf) :
    Close (real e family w t) (interact e family t start) (dy 130)

theorem ownerPrivacy {I V : Type} {r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V (2 ^ 20) r)
    (queries : r ≤ 2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20)
    (hreal : RealWitnesses e family w actOf) :
    Close (real e family w t) (interact e family t start) (dy 128)

theorem ownerPrivacyMaxN {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (hn : n ≤ 4962934)
    (queries : r ≤ 2 ^ 96 + 1369 * n + 2 ^ 28 * n)
    (hreal : RealWitnesses e family w actOf) :
    Close (real e family w t) (interact e family t start) (dy 128)
```

At \(n = k = p = 2^{20}\) and \(q = 2^{96}\) (so \(r \le 2^{96} + 1369 \cdot 2^{20} + 2^{28} \cdot 2^{20}\)), the proved inequalities in [Owner.lean](lean/P14/Owner.lean) give:

- **Proved rational enclosure (`owner_campaignBound_enclosure`):** \(620900 / 10^{45} < \text{campaignBound}(2^{20}, 2^{96}, 2^{20}, 2^{20}) < 620901 / 10^{45}\), numerically \(6.209003839650002 \cdot 10^{-40}\).
- **Proved bit security (`owner_campaignBound_bits`):** \(2^{-131} < \text{campaignBound}(2^{20}, 2^{96}, 2^{20}, 2^{20}) < 2^{-130}\) (numerically 130.242762 bits, a factor of 4.733 below \(2^{-128}\)).
- **Proved sharp \(2^{-128}\) threshold (`owner_largest_fixed`, `owner_largest_diag`):** \(\text{campaignBound}(n, 2^{96}, k, p) \le 2^{-128} \iff n \le 4{,}962{,}934\), both with \(k = p = 2^{20}\) fixed and along the diagonal \(n = k = p\).

## Mandatory non-vacuity witness and referee probe results

To verify permanently inside Lean that the repaired `RealWitnesses` predicate is inhabited by a real payment rather than empty, I built two new Lean 4.32 modules:

1. **[FreeDisjoint.lean](lean/P15/FreeDisjoint.lean):** Proves `freeMap_eq_zero_of_constrained` (the fixed `Concrete.freeMap x` vanishes at every constrained cell `c < 27 - width (r / 16) (r % 16)` for every `r < 1023`), `realTrace_lanes_indep` (all 31 AIR lanes are invariant under `Concrete.freeMap x` and helper masks), `realTrace_copyLane_indep` (both copy-argument lanes are invariant under `Concrete.freeMap x`), and the master bridge theorem `validPayment_of_valid`. Given any valid logical-row-order payment trace `v : ValidTrace (Payment.relation a.statement D)`, `validPayment_of_valid` constructs the honest rational copy-helper function `honestActOf a.statement (coeffWitness v.1)` (setting the helper value to `0` at denominator poles where `copyLane` already multiplies by `pd * cd = 0`) and proves `ValidPayment a (coeffWitness v.1) (honestActOf a.statement (coeffWitness v.1))` universally over all `x : V M 8250` and all challenges `z : IOP.Challenges F`.
2. **[NonVacuity.lean](lean/P15/NonVacuity.lean):** Mirrors the Poseidon2 round permutation symbolically over the base field `M` (avoiding kernel reduction of concrete fifth-power S-box chains) and constructs a concrete nontrivial withdrawal statement `wData : Payment.Public` with `transfer = false`, `asset = 1`, `fee = 37`, `amount = 100`, `change = 50`, `spent = 187`, `rest = 87`, and `appendIndex = 0`, paired with its symbolically derived Merkle roots, nullifier, commitments, and 1,024-row base trace `wTraceLog` over `V2.Referee.Sound.probeGeometry` (which satisfies `Codes probeGeometry` via `probeCodes`). The module proves:
   - `wData_validPublic`: `Payment.validPublic wData` (non-zero withdrawal amount, valid asset, in-range append index, and conservation `187 = 100 + 50 + 37`);
   - `wTraceLog_valid`: `Valid (Payment.relation wStmt probeGeometry) wTraceLog` (all 31 AIR lanes and all 133 copy edges vanish on all 1,024 rows);
   - `wTraceCoeff_normal`: `normal (coeffWitness wTraceLog)` (inactive-row column sums vanish after placing the balancing residual in row 1023);
   - `wRealWitnesses`: `RealWitnesses e wFamily (wWitness e) wActOf` holds for the `Unit`-indexed withdrawal family;
   - `nonvacuous_campaignPrivacy_one`, `nonvacuous_ownerPrivacy130`, `nonvacuous_ownerPrivacy`, `nonvacuous_ownerPrivacyMaxN`, and `nonvacuous_summary`: direct instantiations of all four headline theorems at `wFamily`, `wWitness e`, and `wActOf` (at `n = 1, r = 1` with `onePaymentClient`, at `n = 2^20`, and at `n = 4,962,934`).

### Re-running `Referee/P14Probe.lean`

I first compiled the unmodified Pass 14 referee probe (`docs/v2-128/lean/Referee/P14Probe.lean`, SHA-256 `e770bb2c804f`) against the repaired model. As required, the old unsatisfiability probes failed to compile (exit `1`, `14.85 s` wall, `4,059,172 KiB` peak RSS, `0` swaps): `Concrete.col badFreeCoord = 0` failed at line 101 (because `Concrete.col badFreeCoord` now equals `24`), and `p14_realWitnesses_unsat` failed at line 201 (breaking `p14_ownerPrivacy_premises_imply_false` and `p14_campaignPrivacy_pos_n_vacuous`). Parts 2, 3, and 4 compiled without error.

I then updated Part 1 of [Referee/P14Probe.lean](lean/Referee/P14Probe.lean) (SHA-256 `d047167534a7`) to replace those failed unsatisfiability probes with permanent satisfiability probes (`p15_freeMap_uses_trailing_col24`, `p15_rows_invariant_under_badMaskVec`, `p15_validPayment_sat`, `p15_realWitnesses_sat`, `p15_campaignPrivacy_nonvacuous`, `p15_ownerPrivacy130_nonvacuous`, `p15_ownerPrivacy_nonvacuous`, and `p15_ownerPrivacyMaxN_nonvacuous`), keeping Parts 2, 3, and 4 intact. The updated probe compiled cleanly (`exit 0`, `6.44 s`, `4,068,032 KiB`, `0` swaps, 0 warnings, all 17 `#print axioms` declarations strictly `[propext, Classical.choice, Quot.sound]`).

## Explicit modelling assumptions for Section (e) departures

Under V2-PIN-1, Rust overlays and prover extraction artefacts are pinned and cannot be modified without a pin bump. In addition, the random-oracle model `Wire.real` abstracts several implementation details of the pinned V2-PIN-1 prover (`AspisV2Prover/Funs.lean`, `4dced9af`). I state each item from Section (e) of [REFEREE-LEAN-P14.md](REFEREE-LEAN-P14.md) as an explicit named modelling assumption of the Pass 15 privacy theorem:

- **Assumption A1 (Public result surface and CSPRNG entropy, addressing F2):** `Wire.real` models the caller-visible output of a payment by the four-constructor type `Result` (`failedSeed`, `failedScan`, `exhausted`, or `proof attempt bytes`) and models `master_seed` as a uniform independent 256-bit draw. Applying the theorem to the pinned Rust prover assumes that `getrandom::fill` (`f5w24_prover.rs:1872`) produces fresh 256-bit entropy without failure, that callers invoke `prove_f5w24` without exposing the diagnostic `(ranks, attempt)` return value of `prove_f5w24_with_ranks`, and that internal error variants (`Error::Entropy`, `Error::Semantic`, `Error::Query`, `Error::Merkle`, `Error::Allocation`) and wall-clock retry durations are not disclosed to the adversary. Distinguishing `Error::Semantic` (immediate abort, e.g. 2-try `sample_f_uniform_row` rejection at `f5w24_prover.rs:450-462`) from `Error::Rejected` (retry) is outside `Result` and remains unmodelled until a prover-refinement pass.
- **Assumption A2 (Fixed two-block `TRACE-NOISE` rejection window, addressing F3):** `Wire.real` caps each `TRACE-NOISE` M31 draw at two SHA-256 blocks and aborts with `failedSeed` on double rejection (contributing `nL ≈ 2.79e-61` to `campaignBound`), whereas `f5h_privacy.py:70-80` loops (`counter += 1`) until a non-`2^31 - 1` word is obtained. Applying the bound assumes the negligible `~2^-496`-per-slot tail difference between two-block truncation and unbounded rejection sampling, together with any local timing variation on `2^31 - 1` hits, is unobservable.
- **Assumption A3 (Eager versus lazy 8-attempt coin derivation, addressing F4):** `Wire.real` derives private hash coins for all eight attempts eagerly (`151,520,064` internal hashes per payment), whereas `prove_f5w24_with_master_seed` (`f5w24_prover.rs:1849-1860`, `AspisV2Prover/Funs.lean:39947-40033`) derives attempt `a` lazily only after attempts `< a` return `Error::Rejected`. In the random-oracle model eager derivation is conservative (it gives the real game at least as many hidden queries as the lazy prover); applying the theorem assumes the adversary does not observe wall-clock proving time proportional to the winning attempt index.
- **Assumption A4 (Fresh `master_seed` discipline under non-durable per-attempt nonce store, addressing F5):** `prove_f5w24_attempt` (`f5w24_prover.rs:1513`) instantiates a fresh `InMemoryStateOnlyMaskNonceStore::default()` on each attempt instead of a durable cross-payment nonce store. Applying `Wire.real` assumes that every payment invocation uses a fresh CSPRNG `master_seed` and that no caller or test harness replays a `master_seed` across payments.
- **Assumption A5 (Single random oracle, LogUp pole handling, and no prover code refinement):** `Wire.real` models SHA-256 as a single random oracle `Bytes → Fin (2^256)`, whereas the pinned prover routes Merkle leaf and subtree hashing through `speed_kernels` SIMD SHA-256 (`f5w24_prover.rs:1252-1277, 1491`). On a LogUp denominator pole (`pd = 0`, event probability at most `133 / |F| < 2^-147` under uniform `χ ∈ F`), `build_copy_helper_f5w24` (`f5w24_copy.rs:761-766`) omits the `1/pd` and `1/cd` terms for that edge, whereas `honestActOf` ([FreeDisjoint.lean](lean/P15/FreeDisjoint.lean#L679-L694)) assigns the negative partial sum to a chosen pole row `k₀`. Proving that the SIMD SHA-256 kernels match the generic scalar SHA-256 specification, reconciling LogUp pole handling, and proving that `AspisV2Prover/Funs.lean` (`4dced9af`) refines `Wire.real` remains an open obligation.

## Build provenance and verification receipts

All Lean builds ran on `BUILD_HOST` under `BUILD_USER` in an isolated sibling workspace created beside the prepared tree (leaving the prepared tree and simulator keys untouched). Every module was compiled in its own single-file capped scope (`systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, `-j1`, Lean `-M6144`). Base branch commit before Pass 15 edits: `035bcf7bfc5`.

### Aggregate measured build summaries

- **Lean 4.32 (`leanprover/lean4:v4.32.0`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`):** `281` unique modules compiled (covering 100% of the 250-module transitive closure of `P6.Free`, all audits `P6.Audit` through `P14.Audit`, both new `P15` modules, `Referee.SoundGeometry`, and `Referee.P4Probe` through `Referee.P14Probe`), all exit `0`, total wall time `1,504.28 s`, maximum peak RSS `6,128,672 KiB`, maximum swap `0`. Across all `Audit`, `P15`, and `Referee` logs, `2,608` `#print axioms` records were audited with `0` unexpected axioms (`[propext, Classical.choice, Quot.sound]` only). Full receipt table: [P15-receipts.tsv](lean/P15-receipts.tsv).
- **Lean 4.36 soundness closure (`leanprover/lean4:v4.36.0`, Mathlib `9d581dfff2e41de989072ea63abf3daf69311520`):** `10 / 10` modules in `P6.Free`'s transitive closure through `SoundAudit.lean` compiled, all exit `0`, total wall time `34.61 s`, maximum peak RSS `4,481,748 KiB`, maximum swap `0`, all 16 headline soundness theorems strictly `[propext, Classical.choice, Quot.sound]`. `python3 docs/v2-128/lean436/check_statements.py` verified all `175` ported modules (`965` definitions, `1,071` theorems, `21` instances) byte-identical. Full receipt table: [lean436/p15-runs.tsv](lean436/p15-runs.tsv).
- **Lean 4.36 verifier refinement (`refine/`):** `218 / 218` affected targets in the `279`-target `port436-runs.tsv` suite (all targets importing `P6.Free` via `Word.lean -> P10.Merkle`, including `Audit.lean`, `LibraryAudit.lean`, `ScanAudit.lean`, `PreparationAudit.lean`, `OpeningAudit.lean`, and `TreeSuffix.lean`) recompiled against the rebuilt `lean436` `.olean`s and pinned `AspisV2/Funs.olean`, all exit `0`, total wall time `501.41 s`, maximum peak RSS `5,500,648 KiB`, maximum swap `0`, `735` `#print axioms` records with `0` unexpected axioms and zero edits to any `refine/*.lean` file. Full receipt tables: [refine/p15-runs.tsv](refine/p15-runs.tsv) and [refine/p15-axioms.tsv](refine/p15-axioms.tsv).
- **Pin and manifest integrity:** Because `lean/P9.sha256` and `lean/P10.sha256` record checksums for `lean/P6/Free.lean` and `lean/P6/Noise.lean`, I updated those two entries in both manifests after recompiling `P9.Audit` and `P10.Audit` cleanly (`P6/Free.lean`: `9a4ee465c809` to `7974519c904e`; `P6/Noise.lean`: `16c9044e81b3` to `caeefb54024f`). `bash docs/v2-128/pin_check.sh .` passes `28 / 28` checks (`0` failures), confirming V2-PIN-1 overlays, extraction records, and committed Lean manifests remain intact. All Pass 15 changed and added files are recorded in [P15.sha256](lean/P15.sha256).

### Selected measured single-file receipts

| Target | Toolchain | Source SHA-256 (prefix) | Exit | Wall (s) | Peak RSS (KiB) | Swap | `#print axioms` |
|---|---|---|---:|---:|---:|---:|---|
| `lean/P6/Free.lean` | 4.32.0 | `7974519c904e` | 0 | 2.91 | 3,418,800 | 0 | standard only |
| `lean/P6/Noise.lean` | 4.32.0 | `caeefb54024f` | 0 | 12.01 | 4,206,428 | 0 | standard only |
| `lean/P6/Guard.lean` | 4.32.0 | `be151e01c41c` | 0 | 2.52 | 3,548,760 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `lean/P6/Audit.lean` | 4.32.0 | `6ddb4a9bf3e4` | 0 | 1.76 | 3,419,788 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `lean/P9/Audit.lean` | 4.32.0 | `93771706e8cf` | 0 | 1.71 | 3,458,464 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `lean/P10/Audit.lean` | 4.32.0 | `ec179eac0ed4` | 0 | 1.71 | 3,473,856 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `lean/P11/Guard.lean` | 4.32.0 | `0ea746e03352` | 0 | 6.53 | 3,430,588 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `lean/P11/Audit.lean` | 4.32.0 | `c6e37a2bd542` | 0 | 2.12 | 3,480,492 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `lean/P12/Audit.lean` | 4.32.0 | `58a255638440` | 0 | 2.62 | 3,506,176 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `lean/P13/Audit.lean` | 4.32.0 | `3ef92ed99902` | 0 | 1.77 | 3,508,408 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `lean/P14/Instance.lean` | 4.32.0 | `f22fdd4a81aa` | 0 | 5.08 | 3,569,404 | 0 | standard only |
| `lean/P14/Attempted.lean` | 4.32.0 | `194ddd9a9a3f` | 0 | 11.85 | 4,493,228 | 0 | standard only |
| `lean/P14/Match.lean` | 4.32.0 | `8c994c0fcd84` | 0 | 23.35 | 4,682,032 | 0 | standard only |
| `lean/P14/Inject.lean` | 4.32.0 | `aa04992a7d58` | 0 | 2.42 | 3,574,280 | 0 | standard only |
| `lean/P14/Hybrid.lean` | 4.32.0 | `8532c426a63e` | 0 | 16.36 | 4,525,036 | 0 | standard only |
| `lean/P14/Measure.lean` | 4.32.0 | `83a342c86a7b` | 0 | 261.22 | 5,007,408 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `lean/P14/Owner.lean` | 4.32.0 | `804e46fe290d` | 0 | 6.15 | 3,623,020 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `lean/P14/Audit.lean` | 4.32.0 | `a92a2a0c8523` | 0 | 2.90 | 3,546,628 | 0 | 453/453 match refreshed `P14-statements.txt` (4/4 headline identical, 18 intermediate updated to `coeffRelation`); standard only |
| `lean/P15/FreeDisjoint.lean` | 4.32.0 | `ffe2f734dfa1` | 0 | 15.03 | 4,363,664 | 0 | `[propext, Classical.choice, Quot.sound]` (4/4) |
| `lean/P15/NonVacuity.lean` | 4.32.0 | `419eddb04083` | 0 | 39.11 | 3,935,284 | 0 | `[propext, Classical.choice, Quot.sound]` (9/9) |
| `lean/Referee/P14Probe.lean` (unmodified) | 4.32.0 | `e770bb2c804f` | 1 | 14.85 | 4,059,172 | 0 | Expected failure on L101 (`col = 0`) and L201 (`unsat`) |
| `lean/Referee/P14Probe.lean` (updated) | 4.32.0 | `d047167534a7` | 0 | 6.44 | 4,068,032 | 0 | `[propext, Classical.choice, Quot.sound]` (17/17) |
| `lean/Referee/P6Probe.lean` | 4.32.0 | `a699bde66105` | 0 | 7.22 | 3,545,296 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `lean436/P6/Free.lean` | 4.36.0 | `7974519c904e` | 0 | 2.46 | 3,588,688 | 0 | standard only |
| `lean436/P6/Noise.lean` | 4.36.0 | `3a2b50699669` | 0 | 13.64 | 4,481,748 | 0 | standard only |
| `lean436/SoundAudit.lean` | 4.36.0 | `9a28e823bfe7` | 0 | 1.32 | 3,603,992 | 0 | `[propext, Classical.choice, Quot.sound]` (16/16) |
| `refine/Audit.lean` | 4.36.0 | `5936ab976db0` | 0 | 1.52 | 4,128,992 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `refine/LibraryAudit.lean` | 4.36.0 | `fbf697fdcd14` | 0 | 1.49 | 4,132,732 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `refine/ScanAudit.lean` | 4.36.0 | `5717ee0c2091` | 0 | 1.46 | 4,135,628 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `refine/PreparationAudit.lean` | 4.36.0 | `4482bfbd020b` | 0 | 1.50 | 4,138,980 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `refine/OpeningAudit.lean` | 4.36.0 | `3fb874168f4d` | 0 | 1.65 | 4,143,912 | 0 | `[propext, Classical.choice, Quot.sound]` |
