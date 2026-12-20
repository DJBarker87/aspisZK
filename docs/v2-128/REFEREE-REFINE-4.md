# Independent Referee Report: V2 Forward Verifier Refinement Repair (`REFINE8`)

## Verdict

**ACCEPT-WITH-SCOPE** on the forward verifier refinement repair in `docs/v2-128/REFINE8.md` and `docs/v2-128/refine/fwd8/*` (targeting `V2-PIN-1`, rewritten verifier ELF `86bd5702`, strict Aeneas emission `AspisV2/Funs.lean` `d43f8547`). All six audit checks are **CONFIRMED** by independent inspection, clean-room recompilation from an empty `fwd8` object directory in capped zero-swap scopes on `BUILD_HOST`, and adversarial Lean probes in [Refine4Probe.lean](refine/Referee/Refine4Probe.lean).

Both blocking composition defects identified in [REFEREE-REFINE-3.md](REFEREE-REFINE-3.md) are closed inside the Lean 4.36.0-rc2 kernel. The repaired forward theorems instantiate the concrete V2 circle geometry `v2Geometry` with `v2Codes` discharged, use the explicit computable challenge decoders `v2EquivFDec` and `v2PackingDec` together with the stereographically scaled wire layout `v2ScaledLayout`, eliminate `QueryOrderAligned` by transporting the byte-oracle reduction to exact transcript scan order, and remove the deterministic trace-hygiene premises `TraceConditions`, `LeafInjective`, and fixed-function `SHA H` in favour of an adaptive `Q`-query `Exchange.byteRun` bound. Target not yet established for the overall V2 security contract of more than 128 bits of classical attack-work security without grinding, because the quadratic collision term `(3Q² + Q) / 2²⁵⁷` crosses `1/2` near `Q ≈ 2¹²⁷·¹⁹⁰⁴`, and external obligations covering `BCH25_Theorem_4_6 G`, allocator reservations, the nine-definition Rust standard-library model, reverse completeness, caller and pool settlement checks, and the host-to-SBF runtime boundary remain outside the forward-refinement theorem.

## Summary of the Six Audit Checks

| Check | Question audited | Rating | Key evidence in [Refine4Probe.lean](refine/Referee/Refine4Probe.lean) |
|---|---|---|---|
| 1 | Headline forward theorem uses `v2Geometry`, `v2Codes`, `v2ScaledLayout`, and strict decoders, with no unscaled layout in its dependency cone | **CONFIRMED** | Programmatic cone traversal (`collectCone`) over all six headline theorems; `probe_scaled_layout_and_strict_decoders` |
| 2 | `QueryOrderAligned` is eliminated and the scan-ordered model matches the refereed soundness theorem in strength and bound shape | **CONFIRMED** | `probe_orderedAccept_iff_accept_at_index`, `probe_ordered_accepts_unsorted_realOrd`, `probe_ordered_bound_matches_refereed` |
| 3 | Adaptive `byteRun` refinement covers interleaved calls, repeated keys, and rejected suffixes without assuming trace cleanliness or leaf injectivity | **CONFIRMED** | `probe_adv_schedule_consistent_and_cached`, `probe_cached_out_of_order_adaptive_vs_interleaved`, `probe_dirty_colliding_trace_in_domain` |
| 4 | Full statements, hypotheses, satisfiability, non-circularity, and `Q = 2⁹⁶` bit recomputation for `adaptive_failure_bound` and `interleaved_failure_bound` | **CONFIRMED** | `probe_adaptive_failure_bound_sig`, `probe_interleaved_failure_bound_sig`, `probe_caller_hypotheses_jointly_sat`, `probe_adaptive_and_interleaved_at_2_96`, and exact rational check |
| 5 | Fixture theorem assumption of translated acceptance is non-circular for the headline claim and scoped only to example non-vacuity | **CONFIRMED** | `probe_withdrawal_order_unconditional` and inspection of `Withdrawal8.lean` |
| 6 | Clean recompilation of all 14 `refine/fwd8/*.lean` modules from an empty object directory in capped zero-swap scopes and `#print axioms` verification | **CONFIRMED** | 14/14 modules + `Refine4Probe.lean` exit 0, 0 swaps, 93/93 axiom reports identical to `axioms.tsv` |

## Check 1: Concrete Geometry, Scaled Wire Layout, and Strict Decoders

**Rating: CONFIRMED.**

To verify the actual dependency closure without relying on module imports or prose claims, we ran a recursive constant traversal (`collectCone`) inside [Refine4Probe.lean](refine/Referee/Refine4Probe.lean) across all six headline theorems in `fwd8/*`. Every soundness-composed theorem (`adaptive_failure_bound`, `interleaved_failure_bound`, `forward_failure_bound`, `v2_ordered_scaled_online_byteOracle`, and `withdrawal_failure_bound`) contains `v2Geometry`, `v2Codes`, `v2ScaledLayout`, `v2EquivFDec`, and `v2PackingDec` in its transitive constant cone. The forward acceptance theorem `emitted_accepts_v8_library4` contains `v2Geometry`, `v2ScaledLayout`, `v2EquivFDec`, and `v2PackingDec` (and composes with `v2Codes` in `Compose8.lean`). None of the six cones contains any of the nine superseded or forbidden constants: `QueryOrderAligned`, `GeometryLineMatch`, `LayoutOpeningMatch`, `TraceConditions`, `emitted_accepts_v2`, `Geom.v2_online_byteOracle`, `Geom.v2EquivF`, `Geom.v2Packing`, or `RO.fill`.

The traversal detected one benign reference to `Geom.v2Layout` inside all six cones (total size `46,575` constants for `adaptive_failure_bound` and `46,743` for `interleaved_failure_bound`). Inspecting every direct parent of `Geom.v2Layout` in each cone showed that it enters exclusively through the four proof-irrelevant Merkle-path fields `v2ScaledLayout._proof_1` through `v2ScaledLayout._proof_4` in `docs/v2-128/lean436/GeomDec/ScaledLayout.lean` (`height`, `distinct`, `foldedHeight`, and `foldedDistinct`). No theorem in `fwd8/*` reads leaf coordinates through `Geom.v2Layout.c1`, `Geom.v2Layout.c2`, `Geom.v2Layout.fold`, or `RO.fill`.

In `probe_scaled_layout_and_strict_decoders`, we verified four concrete properties of the scaled layout and strict decoders. First, `v2ScaledLayout.c1 (0, 0) realC1Leaf 0` strictly differs from `Geom.v2Layout.c1 realC1Leaf 0` on lane 0 of a canonical C1 wire leaf because of the non-unit stereographic factor `(1 + t²)⁵¹²`. Second, `v2ScaledLayout_U_eq_circleInvMap` cancels `(1 + t²)⁵¹²` identically against `v2Geometry.inv₀` to recover `circleInvMap` on unscaled wire bytes. Third, `decodeC1LeafStrict`, `decodeC2LeafStrict`, `decodeFoldLeafStrict`, and `decodeM31Strict` reject truncated slices and non-canonical limbs such as `p = 2³¹ − 1`. Fourth, `parseProof` (which appears inside `orderedScaledOnlineAccepted` and `ExtractsAt`) enforces `format x` and therefore guarantees strict canonical decoding across all 21 opening triples (`StrictFormat.parseProof_strict_openings`).

## Check 2: Elimination of `QueryOrderAligned` and Ordered-Model Equivalence

**Rating: CONFIRMED.**

`QueryOrderAligned` is absent from every file and every transitive constant cone in `fwd8/*`, and no renamed permutation-alignment predicate appears in `OrderedScaled.lean`, `SupertraceLift.lean`, `TopForward8.lean`, `Compose8.lean`, `Adaptive8.lean`, or `Interleave8.lean`. Instead, `OrderedScaled.lean` defines `OrderedAccept D A m T w ord` by taking the scan-order 21-tuple `ord : Fin 21 → Line₁` extracted from `traceScanTuple` directly into the three post-query stages (`.residual`, `.finalBatch`, and `.finalRounds`) while leaving the semantic sumcheck, out-of-domain distinctness, and both fold equations unchanged.

We verified equivalence in strength with the refereed soundness model in two ways. In `probe_orderedAccept_iff_accept_at_index`, we proved that `OrderedAccept D A m T w (IOP.index D m w)` is logically equivalent to `IOP.Accept D A m T w` field for field when the scan order happens to match `enumSet`. In `probe_ordered_bound_matches_refereed`, we verified that `v2_ordered_scaled_online_byteOracle` yields the exact same probability bound `Q * (RO.factor * readLimit) + J Q`, with `RO.factor - 1 < 2⁻⁹⁵` and `RO.factor * readLimit < R`, as `GeomDec.v2_scaled_online_byteOracle`, for the same extraction failure event (`extract ... = some wit ∧ Valid (Payment.relation p.toStatement v2Geometry) wit`). Because `orderedScaledRegistration` reads `pathScanOrder path` from the `.queries` ancestor cell strictly before `.residual` is sampled, the degree-20 residual polynomials register in the same `Polys G 2 20` slot of `Game v2Geometry m` and reuse `Exchange.reduction` unchanged. In `probe_ordered_accepts_unsorted_realOrd`, we confirmed that the unsorted 21-tuple `realOrd` from `SPL-withdrawal-fee37` (where draw 1 is `1910237` and draw 2 is `357376`) is injective, non-monotone, and returned verbatim by `scanTupleOf`.

## Check 3: Adaptive `byteRun` Schedules Without Trace Cleanliness or Leaf Injectivity

**Rating: CONFIRMED.**

Neither `adaptive_failure_bound` nor `interleaved_failure_bound` assumes `TraceConditions`, `LeafInjective`, `Clean`, or a fixed host hash function `H` satisfying `SHA H`. For any trace `z = byteRun u Q [] y`, `TraceFromClean.lean` derives `OrderedStates`, `Uncontested`, and `LeafInjective` from a clean `Exchange.Lift` of `z`, while any trace lacking a clean lift lies inside `Uncovered8`, whose probability over `y` is bounded inside `J Q = (3Q² + Q) / 2²⁵⁷` by `Exchange.reduction`. Furthermore, `Oracle8.lean` abstracts the three host hash declarations (`solana_hash.Hash`, `solana_hash.Hash.to_bytes`, and `solana_sha256_hasher.hashv`) across 512 constants and submits every resulting inductive, definition, and theorem to the Lean kernel, allowing `Adaptive8.lean` to instantiate the completion `completion z` per random tape `y` and tie it back to `Explicit.verify_unobserved_with_slices` by definitional equality (`param_explicit`).

To test adversarial schedules directly, we constructed an explicit stateful caller `advScheduleUser : Exchange.User` in [Refine4Probe.lean](refine/Referee/Refine4Probe.lean) that issues a pre-query (`advKeyA`), an adaptive interleaving junk query depending on the first oracle digest, a second target query (`advKeyB`), a duplicate repeat of `advKeyA`, and two trailing malformed or rejected suffix queries. In `probe_adv_schedule_consistent_and_cached`, we proved symbolically over all 6-word tapes `y` that `byteRun advScheduleUser 6 [] y` has length 6, satisfies `TraceConsistent`, serves the exact cached digest `y 0` on the duplicate query while ignoring `y 3`, preserves `z.lookup` on `advKeyA` and `advKeyB` despite the trailing rejected suffix, and retains `[(advKeyB, y 2), (advKeyA, y 0)]` as a chronological `Sublist`.

In `probe_dirty_colliding_trace_in_domain`, we constructed `collidingLeafUser` querying two distinct valid C1 leaves (`realC1Leaf` and an all-zero payload leaf) and proved that a constant tape `y = fun _ => d` falsifies `LeafInjective` on `byteRun collidingLeafUser 2 [] y`, while both `adaptive_failure_bound` and `interleaved_failure_bound` apply to `collidingLeafUser` with no cleanliness or injectivity hypothesis.

Two scope distinctions merit explicit mention. First, `probe_cached_out_of_order_adaptive_vs_interleaved` demonstrates that `AdaptiveFailure` is strictly more general than `InterleavedFailure`: if an attacker pre-queries `advKeyB` before `advKeyA` and a caching verifier later reuses `advKeyB` without re-issuing an oracle call, the chronological `Sublist` condition inside `InterleavedFailure` fails, whereas `recordedHandler z` inside `AdaptiveFailure` still returns both recorded digests and keeps the run inside the bounded event. Second, `pay : Payment.Public` is fixed before sampling `y`, whereas `pub`, `o`, `b`, `s`, and `env` are existentially quantified inside the failure event and may depend adaptively on the full log `z`. In addition, the stateless `Handler` duplicate-call blindness noted in [REFEREE-REFINE-3.md](REFEREE-REFINE-3.md) still separates call multiplicity of `Program` terms from compiled Aeneas execution, although `AdaptiveFailure` depends only on key membership in `z` rather than multiplicity and `check_histories.py` confirms 44 digest expressions across the 48 bodies.

## Check 4: Full Statements, Hypothesis Audit, and `Q = 2⁹⁶` Numerics

**Rating: CONFIRMED.**

Running `#check` inside [Refine4Probe.lean](refine/Referee/Refine4Probe.lean) prints the exact Lean 4.36.0-rc2 signatures of the two headline adaptive theorems:

```lean
adaptive_failure_bound : ∀ (pay : Payment.Public),
  ExactReservations →
    ∀ (u : User),
      BCH25_Theorem_4_6 G →
        ∀ (Q : ℕ),
          prob (Sound.event fun y => AdaptiveFailure pay Q (byteRun u Q [] y)) ≤
            ↑Q * (RO.factor * readLimit) + J Q

interleaved_failure_bound : ∀ (pay : Payment.Public),
  ExactReservations →
    ∀ (u : User),
      BCH25_Theorem_4_6 G →
        ∀ (Q : ℕ),
          prob (Sound.event fun y => InterleavedFailure pay Q (byteRun u Q [] y)) ≤
            ↑Q * (RO.factor * readLimit) + J Q
```

Expanding `AdaptiveFailure`, `InterleavedFailure`, `ExactReservations`, and the nine-definition `FunsExternal.lean` template gives the complete hypothesis and trust inventory below.

| Location | Premise or boundary | Meaning | Satisfiability and non-circularity |
|---|---|---|---|
| Theorem premise 1 | `hRes : ExactReservations` | `Reservation 64#usize ∧ Reservation 60#usize` (`Vec::try_reserve_exact` on empty `Vec Quintic` succeeds at capacities 64 and 60; unused 120 dropped) | Satisfied by any allocator with ≥64-element capacity; does not imply witness existence or soundness |
| Theorem premise 2 | `bch : BCH25_Theorem_4_6 G` | External proximity-gap theorem (BCH+25 Theorem 4.6) for Reed-Solomon codes over `G` | Published cryptographic theorem; does not make `AdaptiveFailure` empty |
| Event conjunct 1 | `Payment.validate pay = some pay.toStatement` | Valid public payment fields and canonical frontier transition | Jointly satisfiable with `StatementMatch` and 2,037-byte `publicBytes` on real fee-37 withdrawal data (`probe_caller_hypotheses_jointly_sat`) |
| Event conjuncts 2–3 | `PublicMatch pub o (publicBytes pay env)` and `StatementMatch pub pay.toStatement` | Caller-supplied typed `PairForestTerminalStatement24` and optional public slices match `pay` and `env` | Legitimate caller boundary outside `verify_unobserved_with_slices`; verified satisfiable on non-trivial withdrawal data |
| Event conjunct 4 | `verify_unobserved_with_slices (dispatch (recordedHandler z)) pub o b s = Result.ok (.Ok ())` (and `dispatch (oracle H)` + `Sublist z` in `InterleavedFailure`) | Translated verifier accepts proof `b` against recorded oracle answers in `z` | Standard soundness trigger; non-circular because failure requires acceptance without a valid witness |
| External stdlib model | Nine definitions in `library4.py` (`FunsExternal.lean` `85c5228c...`) | Concrete Lean models of `Vec::as_slice`, `Array::map`, `Slice::as_chunks`, `core::mem::drop`, and five pass-4 stdlib slots | Discharges `StdBoundary` inside Lean (`stdBoundary_library4`); applying to compiled Rust assumes these nine models match Rust's stdlib |

Notice that for any valid payment `pay` that has no valid spend witness (`¬ ∃ wit, Valid (Payment.relation pay.toStatement v2Geometry) wit`), the witness-extraction conjunct in `ExtractsAt` is false, so `AdaptiveFailure pay Q z` reduces directly to existence of matching `(pub, o, b, s, env)` accepted by the translated verifier on `z`. Neither theorem premise implies that conclusion.

We independently recomputed `Q * (RO.factor * readLimit) + (3Q² + Q) / 2²⁵⁷` in 100-digit exact rational arithmetic (Python `fractions.Fraction` and `decimal.Decimal`) from the Lean definitions `readLimit = (659/1000) * 2⁻¹³³`, `atom = ⌈2²⁵⁶ / p⁵⌉ / 2²⁵⁶`, `accepted = atom / (1 − p · atom)`, and `factor = max(1, (atom · p⁵)⁵⁸, (accepted · (p⁵ − p))³)` with `p = 2³¹ − 1`.

| Quantity | Status | Exact value | `−log₂` (computed) |
|---|---|---|---|
| `readLimit = (659/1000) · 2⁻¹³³` | Proved exact in Lean; log computed | `6.051959196812 × 10⁻⁴¹` | `133.6016496297` (`133.6016`) |
| `factor − 1` (attained at 58-block `.affineBatch`) | Proved `< 2⁻⁹⁵` in Lean; value computed | `2.287677529786 × 10⁻²⁹` | `95.1420310471` (`95.1420`) |
| `factor · readLimit` | Proved `< R` in Lean; value computed | `6.051959196812 × 10⁻⁴¹` | `133.6016496297` (`133.6016`) |
| Linear term at `Q = 2⁹⁶` | Computed | `4.794856067747 × 10⁻¹²` | `37.6016496297` (`37.6016`) |
| Quadratic term `J(2⁹⁶) = (3·2¹⁹² + 2⁹⁶) / 2²⁵⁷` | Proved exact; log computed | `8.131516293641 × 10⁻²⁰` | `63.4150374993` (`63.4150`) |
| **Combined bound at `Q = 2⁹⁶`** | **Proved `∈ (2⁻³⁸, 2⁻³⁷)` in Lean; log computed** | **`4.794856149062 × 10⁻¹²`** | **`37.6016496052` (`37.6016`)** |
| Combined bound at `Q = 2¹²⁷` | Proved `< 2/5` in Lean; log computed | `0.385296875000` | `1.3759576100` (`1.3760`) |
| Combined bound at `Q = 2¹²⁸` | Computed | `1.520593750000` | `−0.6046347664` (`> 1`) |

In `probe_adaptive_and_interleaved_at_2_96`, we proved directly in Lean that both `adaptive_failure_bound` and `interleaved_failure_bound` are strictly below `2⁻³⁷` at `Q = 2⁹⁶`, and proved the two-sided rational bracket `2⁻³⁸ < 2⁹⁶ · (factor · readLimit) + J(2⁹⁶) < 2⁻³⁷`. The combined upper bound crosses `1/2` at `Q ≈ 2¹²⁷·¹⁹⁰⁴` (and `J(Q)` alone crosses `1/2` at `Q ≈ 2¹²⁷·²⁰⁷⁵`), confirming the honest statement in `REFINE8.md` that the campaign bound does not yet establish more than 128 bits of classical security without grinding.

## Check 5: Fixture Theorem Acceptance Assumption (`Withdrawal8.lean`)

**Rating: CONFIRMED (non-circular for the headline claim; non-vacuity scope limit for the fixture example only).**

Assuming translated acceptance is not circular for the headline forward-refinement claim. Soundness and forward refinement state that whenever the verifier accepts a proof, extraction succeeds outside a bounded failure event; acceptance must therefore appear either as a hypothesis of deterministic extraction (`adaptive_extracts`, `forward_extracts`, `forward_extracts_real`) or as a conjunct inside the failure event (`AdaptiveFailure`, `InterleavedFailure`, `WithdrawalFailure`).

For the concrete `SPL-withdrawal-fee37.bin` example (SHA-256 `9de68aead78387d9b37ec697763b181c0c0b497f8272598db0fcaf82776ae49e`, `65,372` bytes), `Withdrawal8.lean` proves two distinct facts. First, `withdrawal_order` (checked in `probe_withdrawal_order_unconditional`) proves unconditionally, without assuming acceptance, that the 420-byte inverse-hint tail forces any accepting run on those bytes to have the exact unsorted scan order `realOrd` (`[108758, 1910237, 357376, ...]`). Second, `forward_extracts_real` assumes translated acceptance `verify_unobserved_with_slices sha pub o withdrawal37 s = Result.ok (.Ok ())` and matching caller inputs (`PublicMatch`, `StatementMatch`, `Payment.validate`) rather than evaluating SHA-256 on `withdrawal37` inside Lean. Because `solana_sha256_hasher.hashv` is uninterpreted in Lean, `Withdrawal8.lean` does not prove inside Lean that `withdrawal37` is actually accepted by the translated verifier; non-vacuity of that premise rests on the external signed LiteSVM measurement on rewritten ELF `86bd5702` (`1,265,449` CU in `extract/matrix.json`). That limitation affects only internal Lean non-vacuity of the fixture example, not the validity of the headline soundness theorems.

## Check 6: Clean Recompilation from an Empty Object Directory and `#print axioms` Audit

**Rating: CONFIRMED.**

### Pre-flight and cache integrity

Running `bash docs/v2-128/pin_check.sh .` in this worktree (git revision `b1132232689`) passed `28/28` checks, and `python3 -B docs/v2-128/refine/fwd8/check_receipts.py` matched all `14` sources, `93` axiom reports, and `SPL-withdrawal-fee37.bin`. A static scan across `docs/v2-128/refine/fwd8/*.lean` found zero occurrences of `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `unsafe`, `implemented_by`, or `@[extern` outside comments.

On `BUILD_HOST`, we created a fresh sibling build workspace with empty `lib/fwd8/` and `lib/Referee/` directories, synced all `docs/v2-128/refine/fwd8/*` files and [Refine4Probe.lean](refine/Referee/Refine4Probe.lean) directly from this worktree, and verified upstream integrity before compiling:

- `Aeneas.olean` SHA-256 matched `V2-PIN-1` (`1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608`).
- All four `AspisV2/*.lean` sources matched `V2-PIN-1` plus `library4.py` (`Funs.lean` `d43f85478bf9...`, `FunsExternal.lean` `85c5228cd0f1...`, `Types.lean` `fd567f06e073...`, `TypesExternal.lean` `0319aaf1b8ec...`), and all four cached `AspisV2/*.olean` files matched bit-for-bit the independent clean nine-definition build from `REFEREE-REFINE-3`.
- All `621` upstream Lean model and refinement files present in `docs/v2-128/lean436/` and `docs/v2-128/refine/` matched their worktree SHA-256 digests with zero mismatches.

### Clean-room recompilation of `refine/fwd8/*.lean` and `Referee/Refine4Probe.lean` (measured)

Every target compiled sequentially with `lake env lean -j1 -M7000 -DElab.async=false` (Lean `4.36.0-rc2`, `b35cb10c`) in its own `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroup against source revision `b1132232689`. All `14/14` `fwd8` modules compiled from an empty `lib/fwd8/` directory with exit status `0`, `0` swaps, cumulative wall time `134.70 s`, and peak RSS `5,981,624 KiB` (`Oracle8.lean`). `Referee/Refine4Probe.lean` compiled cleanly in `26.29 s` at `4,521,800 KiB` peak RSS with `0` swaps and `0` warnings.

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Warnings | Source SHA-256 (12 hex) |
|---|---:|---:|---:|---:|---:|---|
| `fwd8/OrderedScaled.lean` | 0 | 14.61 | 3,689,276 | 0 | 0 | `ae3243e164d3` |
| `fwd8/StrictFormat.lean` | 0 | 4.33 | 3,645,272 | 0 | 0 | `601ddc03c665` |
| `fwd8/DecoderBridge.lean` | 0 | 9.28 | 4,299,820 | 0 | 3 | `284ab12799fb` |
| `fwd8/TraceFromClean.lean` | 0 | 7.42 | 3,747,628 | 0 | 25 | `a020cff22d8b` |
| `fwd8/ScaledLineRefine.lean` | 0 | 5.47 | 4,345,584 | 0 | 0 | `669836b90baa` |
| `fwd8/SupertraceLift.lean` | 0 | 5.06 | 4,325,960 | 0 | 0 | `440e2eb24d72` |
| `fwd8/TopForward8.lean` | 0 | 13.21 | 4,473,068 | 0 | 2 | `88777a8926c9` |
| `fwd8/Compose8.lean` | 0 | 1.90 | 4,275,048 | 0 | 0 | `7541cc23851d` |
| `fwd8/Oracle8.lean` | 0 | 61.78 | 5,981,624 | 0 | 0 | `9dfbc9643c55` |
| `fwd8/Adaptive8.lean` | 0 | 1.89 | 4,288,860 | 0 | 0 | `1175fdd3a7cf` |
| `fwd8/Interleave8.lean` | 0 | 1.79 | 4,277,804 | 0 | 0 | `0ae0f6d99c0f` |
| `fwd8/RealOrder8.lean` | 0 | 3.05 | 4,303,196 | 0 | 0 | `fa5146300096` |
| `fwd8/Fixture8.lean` | 0 | 2.04 | 4,295,740 | 0 | 0 | `99223c27dacd` |
| `fwd8/Withdrawal8.lean` | 0 | 2.87 | 4,485,144 | 0 | 0 | `bffe75a5ed15` |
| `Referee/Refine4Probe.lean` | 0 | 26.29 | 4,521,800 | 0 | 0 | `e47f52b3502a` |

### `#print axioms` audit

All `93/93` `#print axioms` outputs from our clean `fwd8` logs matched `docs/v2-128/refine/fwd8/axioms.tsv` with zero differences. None of the 93 declarations or 12 probe theorems in `Refine4Probe.lean` depends on `sorryAx` or any custom axiom:

- Pure model, decoder, ordering, and fixture-hint theorems (`v2_ordered_scaled_online_byteOracle`, `withdrawal_order`, `stdBoundary_library4`, and all model/schedule probes) depend exclusively on `[propext, Classical.choice, Quot.sound]`.
- The kernel-checked abstracted extraction theorem `Fwd8Param.V2.Refine.Fwd8.forward_extracts` depends only on `[propext, Classical.choice, Quot.sound, alloc.collections.TryReserveError, alloc.vec.Vec.try_reserve_exact]`, with zero host hash declarations.
- `adaptive_failure_bound`, `interleaved_failure_bound`, `forward_failure_bound`, `emitted_accepts_v8_library4`, `withdrawal_failure_bound`, and `forward_extracts_real` depend on `[propext, Classical.choice, Quot.sound, alloc.collections.TryReserveError, alloc.vec.Vec.try_reserve_exact, solana_hash.Hash, solana_hash.Hash.to_bytes, solana_sha256_hasher.hashv]`. In `adaptive_failure_bound` and `interleaved_failure_bound`, the three `solana_hash` symbols appear syntactically only because `Dispatch.lean:10-11` defines `dispatch d` by struct update `{ sha with digest := ..., digest_into := ... }` referencing `sha`; no equational assumption about the host hash is used.

## Ranked Findings and Remaining Scope Boundaries

No blocking defects were found in `docs/v2-128/REFINE8.md` or `docs/v2-128/refine/fwd8/*`. The remaining scope limits and minor observations are ranked by security and engineering impact below.

1. **Campaign quadratic ceiling below `2¹²⁸` (Scope limit, contract target not yet established).** `J(Q) = (3Q² + Q) / 2²⁵⁷` reaches `1/2` at `Q ≈ 2¹²⁷·²⁰⁷⁵`, and the combined bound reaches `1/2` at `Q ≈ 2¹²⁷·¹⁹⁰⁴`. As `REFINE8.md` states plainly, this bound does not establish more than 128 bits of classical campaign security without grinding.
2. **External cryptographic, allocator, and Rust stdlib premises (Scope limit).** The headline theorems remain conditional on `BCH25_Theorem_4_6 G`, `ExactReservations` (`64#usize` and `60#usize`), the nine Rust standard-library definitions in `library4.py`, random-oracle idealisation of SHA-256, and the translation, SBF compiler, and Solana syscall boundaries outside Lean.
3. **Fixed public payment and external caller/pool checks (Scope limit).** `adaptive_failure_bound` fixes `pay : Payment.Public` before oracle sampling (so simultaneous multi-target adaptive payment selection is not bounded by a single instantiation), and `Payment.validate`, `PublicMatch`, `StatementMatch`, and the on-chain adapter and pool settlement checks remain caller obligations outside `verify_unobserved_with_slices`.
4. **Unproved internal Lean acceptance on `SPL-withdrawal-fee37.bin` (Scope limit, fixture non-vacuity only).** `forward_extracts_real` assumes translated acceptance because `hashv` is uninterpreted in Lean; reverse completeness and concrete-SHA-256 execution remain separate deliverables.
5. **Out-of-order cache reuse separation and stateless `Handler` multiplicity residual (Low / Minor).** `InterleavedFailure`'s chronological `Sublist` condition excludes out-of-order pre-cached reuse covered by `AdaptiveFailure` (`probe_cached_out_of_order_adaptive_vs_interleaved`), and stateless `Handler` equivalence in `DispatchVerifier` does not independently certify duplicate-call counts between `Explicit` and `AspisV2/Funs.lean`.
6. **Residual path-proof edge to `Geom.v2Layout` and 30 linter warnings (Informational).** `v2ScaledLayout` reuses `Geom.v2Layout`'s four Merkle-path proof fields (`height`, `distinct`, `foldedHeight`, `foldedDistinct`) without touching leaf decoding, and 30 non-blocking linter warnings remain in `DecoderBridge.lean` (3), `TopForward8.lean` (2), and `TraceFromClean.lean` (25).

## Where This Comes From

This audit ran on branch `v2-128-refref4` at repository revision `b1132232689` (`V2-PIN-1`, base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, rewritten verifier ELF `86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d`, `AspisV2/Funs.lean` `d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1`, nine-definition `FunsExternal.lean` `85c5228cd0f162fb8d6776dfd987ba3da97436faf6a0a536e7dfa7dce01f2633`). All 14 `fwd8/*.lean` modules and [Refine4Probe.lean](refine/Referee/Refine4Probe.lean) were compiled from empty object subdirectories on `BUILD_USER@BUILD_HOST` with Lean `4.36.0-rc2` inside individual `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroups.
