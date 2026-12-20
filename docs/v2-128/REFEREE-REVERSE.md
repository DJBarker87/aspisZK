# Independent referee report on the V2 reverse verifier refinement

**Verdict: ACCEPT-WITH-SCOPE**

Target not yet established. Overall classical security above 128 bits without grinding within the one-transaction `1,300,000`-CU budget after proof staging still requires justification of the external proximity assumption `BCH25_Theorem_4_6 G`, a concrete campaign bound covering SHA-256 binding and shared oracle calls, prover privacy refinement, and correspondence through the Solana SBF compiler and pool settlement boundary. This report audits the conditional converse theorem in [REVERSE.md](REVERSE.md) and [docs/v2-128/refine/rev/](refine/rev/) against the pinned `V2-PIN-1` verifier ELF `86bd5702` and translated `AspisV2/Funs.lean` `d43f8547`.

Every theorem claimed in [REVERSE.md](REVERSE.md) recompiled cleanly from an empty object directory on `BUILD_HOST` with zero errors, zero `sorry`, zero swap and matching axiom reports, and every native fixture claim reproduced byte for byte. The scope qualification reflects three findings that remain open beyond the reverse proof itself: the forward theorem in [REFINE8.md](REFINE8.md) and this reverse theorem do not share the same acceptance predicate and therefore do not combine into a biconditional without strengthening the forward output and aligning five side conditions; the standalone inner verifier accepts the archived lane-2 native fixture because `output_lane` validation lives in the on-chain SBF adapter rather than in `verify_unobserved_with_slices`; and end-to-end non-vacuity of `WireAcceptance` on the withdrawal proof is verified in Python rather than as a closed Lean witness.

## Summary of checks

| Item | Question | Finding |
|---|---|---|
| 1 | `TopReverse` statement, faithfulness of `WireAcceptance`, and lossless `WireBound` transport | **CONFIRMED** |
| 2 | Same acceptance predicate as forward theorem (`fwd8`, `REFINE8.md`) for an `iff` | **REFUTED** (exact gaps proved in [ForwardReverseCompare.lean](refine/rev/Referee/ForwardReverseCompare.lean)) |
| 3 | Allocation premises at `120 / 64 / 60` quintics exact and named | **CONFIRMED** |
| 4 | Lane-2 vs lane-0 native fixture diagnosis and verifier behaviour | **CONFIRMED** (fixture-generation bug plus adapter-boundary check; reproduced) |
| 5 | `672/672` mutation rejections and `1,254` ordered SHA-256 requests on `BUILD_HOST` | **CONFIRMED** (byte-identical reproduction) |
| 6 | Clean recompilation of all 16 `refine/rev/*.lean` files and `#print axioms` | **CONFIRMED** (clean build in both `FunsExternal.lean` environments) |

## 1. Statement of `TopReverse`, faithfulness of `WireAcceptance`, and `WireBound` (CONFIRMED)

In [TopReverse.lean](refine/rev/TopReverse.lean) (checked independently in [AuditStatements.lean](refine/rev/Referee/AuditStatements.lean)), the primary reverse theorem has the statement:

```lean
theorem verifier_ok_of_wire {Q : ℕ} {t : Exchange.Trace} {l : List (Fin Q)}
    {log : Run.Recorded t basisF l}
    {success : ∀ i, (Online.readCoins basisF v2Geometry (OnlineProof.v2Packing v2Geometry) t log i).isSome}
    (h : SHA H) (ht : TraceSound H t)
    (inputs : InputBytesMatch pub o (publicBytes pay env))
    (valid : StatementValid pub) (stmt : StatementMatch pub pay.toStatement)
    (alloc : VerifierAllocations)
    (drop : DropScratchRawOk) (chunks : SliceAsChunks)
    (slices : SliceContents) (widen : ArrayMapWiden) (factor : ArrayMapFactor)
    (ord : OrderedStates t Q) (unique : Uncontested basisF t Q)
    (accept : WireAcceptance log success leaves pay env (bytes b.val) claims stops) :
    verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())
```

The companion theorem `emitted_ok_v2` specialises `t` to `Refine.history H (Requests pub o b s H)`, replaces `ht`, `ord` and `unique` with `TraceConditions` on that history, and concludes both `verify_unobserved_with_slices sha pub o b s = Result.ok (.Ok ())` and an execution `ps` of `Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices pub o b s` whose flattened hash inputs equal `Requests pub o b s H`.

Inspecting the unmodified model predicate `Run.Online.accepted` in [P10/Sequential.lean](lean436/P10/Sequential.lean) against the pinned translated verifier `AspisV2/Funs.lean` confirms that `Run.Online.accepted` is genuinely insufficient for a converse and that each of the four refinements bundled into `WireAcceptance` is a faithful description of V2's verifier rather than an artificial strengthening:

1. **Query scan order (`OnlineV2.ordOf` vs `IOP.order`).** The original predicate orders the 21 residual terms, right-hand claim and final query weights by `IOP.order (r.w .queries)`, a noncomputable enumeration depending only on the unordered 21-element set. The V2 verifier `TranscriptF5.queries` collects the first 21 distinct low 21-bit indices in first-seen transcript scan order across at most 64 words and evaluates the residual polynomial and query weights in that order. In [QueryOrderModel.lean](refine/rev/QueryOrderModel.lean) `enumSet_not_order_invariant` proves that two distinct orderings share any query set, and in [ScanExecutable.lean](refine/rev/ScanExecutable.lean) `scanNumbers_order` proves that on every successful coin read `OnlineV2.ordOf` takes the computable `scanOrderProbe` branch without reaching the fallback.
2. **Stereographic wire scaling (`fillScaled` via `dsM`).** In [Geom/Codes.lean](lean436/Geom/Codes.lean), `v2Geometry.inv₀` divides each circle lane `s` on fibre `u` by `dsM (u, s) = (1 + tNode (u, s)^2)^512`, whereas the pinned verifier applies the unscaled four-point butterfly `fold::phi` directly to decoded wire leaves. In [QueryOrderModel.lean](refine/rev/QueryOrderModel.lean), `dsM_ne_zero`, `dsM_ne_one` and `not_geometryLineMatch_v2Geometry` prove that this factor never equals 0 or 1 on the V2 domain and that `v2Geometry` violates `GeometryLineMatch`. Multiplying decoded C1 and C2 entries by `dsM` in `fillScaled` cancels the denominator identically (`v2Geometry_inv0_scaleMessages`) while leaving authenticated Merkle leaf bytes and folded leaves unchanged.
3. **Opening-slot alignment (`NodesOrd` vs `∃ perm, Nodes ... perm`).** The original opening predicate in [P10/Wire.lean](lean436/P10/Wire.lean) permits an arbitrary permutation `perm : Fin 21 ≃ Fin 21` between the 21 query positions and the 21 opening slots at offset `12952 + 928*k` and hint slots at `64952 + 20*k`. The pinned verifier pairs query `k` in scan order directly with slot `k` in `checked_geometry_f5`, `projected_f5` and `merged_keys_f5`. Swapping two opening slots and their hints preserves `∃ perm, Nodes ... perm` while causing the verifier to reject. In [RevFormat.lean](refine/rev/RevFormat.lean), `nodesOrd_iff_nodes_aligned` proves `NodesOrd` is equivalent to `Nodes` with `perm` uniquely pinned to `(IOP.order (r.w .queries)).trans ord.symm`.
4. **Exact stopping counts (`StopsMinimal`).** In `parseProof`, the record `stops : Stops` is unconstrained. In the verifier, `sample_ood_f_simul` always stops at the first admissible out-of-domain draw in each stream, and `TranscriptF5.queries_loop0_loop0.body` (`AspisV2/Funs.lean`, lines 39124–39128) tests `accepted_len = 21` before reading each word `i < 8`. Reaching 21 distinct indices on word 7 (the eighth word) of a nonfinal block therefore completes that inner loop with `stop = false` and enters the next block, advancing the transcript state once more. Our independent probe `probe_word7_boundary` in [AuditStatements.lean](refine/rev/Referee/AuditStatements.lean) verifies on an explicit 24-word witness stream that `Partial.scan (8 * 2 + 7)` has cardinality 20 while `Partial.scan (8 * 3 + 7)` has cardinality 21, so `StopsMinimal` forbids `stops.scan = 2` and requires `stops.scan = 3`, matching the Rust loop.

In [WireBound.lean](refine/rev/WireBound.lean), `wire_bound` proves for every fixed `p : Payment.Public`, `env : Envelope`, `u : Exchange.User`, `bch : BCH25_Theorem_4_6 G` and `Q : ℕ`:

$$\Pr[\mathrm{wireMiss}(p, \mathrm{env}, Q, \mathrm{byteRun}(u, Q, [], y))] \le Q \cdot (\mathrm{factor} \cdot \mathrm{readLimit}) + J(Q).$$

The event `wireMiss` uses the exact `WireAcceptance` predicate of `TopReverse.lean` and extracts via `v2Codes` against the unchanged payment relation `Payment.relation p.toStatement v2Geometry`. Because `WireAcceptance` is a conjunction of `OnlineV2.accepted`, `StopsMinimal` and `NodesOrd`, dropping the last two conjuncts embeds `wireMiss` into `OnlineV2.wireFailure` (`wireMiss_included`), and `SoundTransport.v2_online_byteOracle_scanOrder` transports `Exchange.reduction` to `OnlineV2.wireFailure` with zero numerical loss, no additional hypotheses beyond `BCH25_Theorem_4_6 G`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Our referee probes `probe_wire_bound_at_2_96` and `probe_wire_bound_at_2_127` in [AuditStatements.lean](refine/rev/Referee/AuditStatements.lean) confirm the concrete upper bounds `< 2^(-37)` at `Q = 2^96` and `< 2/5` at `Q = 2^127` directly for `wireMiss` under those same three axioms. As in `P10/Sequential.lean`, both `p` and `env` are fixed before sampling (whereas `fwd8`'s `AdaptiveFailure` quantifies `env` existentially after sampling).

## 2. Comparison with the forward theorem in `fwd8` (REFUTED for `iff`)

The forward theorem `V2.Refine.Fwd8.emitted_accepts_v8` (and `emitted_accepts_v8_library4` in [TopForward8.lean](refine/fwd8/TopForward8.lean), summarised in [REFINE8.md](REFINE8.md)) and the reverse theorem `V2.Refine.Rev.verifier_ok_of_wire` do **not** talk about the same acceptance predicate. Together they do not yet establish "translated verifier accepts iff model accepts".

To compare both developments inside one Lean environment, we co-compiled all 16 `refine/rev/*.lean` modules in `fwd8`'s nine-definition `library4.py` workspace (`FunsExternal.lean` `85c5228c...`) and proved four bridge lemmas in [ForwardReverseCompare.lean](refine/rev/Referee/ForwardReverseCompare.lean):

- The mathematical core agrees: `fillScaled v2Layout` is definitionally equal to `scaledFill v2ScaledLayout` (`probe_fillScaled_eq_scaledFill`, by `rfl`), `scanList` equals `partialScanOrdered` (`probe_scanList_eq_partialScanOrdered`), `basisF = v2EquivFDec` and `v2Packing v2Geometry = v2PackingDec` (already proved in `fwd8/DecoderBridge.lean`), and every `WireAcceptance` run implies `orderedScaledOnlineAccepted` after transport (`probe_wireAcceptance_implies_fwd8`).
- Under `library4.py`, all five library premises of `verifier_ok_of_wire` (`DropScratchRawOk`, `SliceAsChunks`, `SliceContents`, `ArrayMapWiden`, `ArrayMapFactor`) discharge via `StdSemantics` (`probe_verifier_ok_of_wire_library4`), reducing the external axioms to the exact five hash and allocation declarations shared with `fwd8`.

The reverse implication (`orderedScaledOnlineAccepted → WireAcceptance`) fails, and five concrete gaps separate the two theorems from a closed biconditional:

1. **Missing `NodesOrd` in `fwd8` (strict predicate gap).** `orderedScaledOnlineAccepted` ([OrderedScaled.lean](refine/fwd8/OrderedScaled.lean), line 883) exports only `∃ perm c₁ c₂ v, Run.Nodes v2Geometry t r x perm c₁ c₂ v`, discarding the slot alignment `perm = (IOP.order ...).trans ord.symm` even though `TopForward8` constructs the leaves from `r.lines`. (`Adaptive8.adaptive_extracts` exports `hints (bytes b.val) lines`, which constrains geometry hints but does not bind leaf-byte slot indices.)
2. **Missing `StopsMinimal` in `fwd8` (strict predicate gap).** `orderedScaledOnlineAccepted` omits both `StopsValid` and the `8*j + 7` stopping clauses `scanBefore` and `scanAt`, even though `TopForward8` internally obtains `StopsValid` and `ScanTest` before discarding them from its conclusion.
3. **Asymmetric statement validation (`StatementValid pub`).** `verifier_ok_of_wire` requires `StatementValid pub` (`PaymentPublic24.validate pub.payment = .ok (.Ok ())` and `validate_transition_24` succeeding). `fwd8` neither assumes nor exports `StatementValid pub`, and `StatementMatch` does not imply `StatementValid pub` because `StatementMatch` omits the checks `live_snapshot.pool == payment.pool()`, `deployment_domain` equality, `sequence == next_pair_index`, and `next_pair_index + 1 == after.next_pair_index`.
4. **Asymmetric encoding and allocation premises.** For `o = none`, `rev`'s `InputBytesMatch` requires `encode_public_bytes` to succeed, whereas `fwd8`'s `PublicMatch` is conditional on success. `rev` requires `VerifierAllocations` at `120`, `64` and `60` quintics, whereas `fwd8` requires `ExactReservations` at `64` and `60` only.
5. **Oracle and operational interfaces.** `fwd8`'s `Adaptive8` operates on an adaptive log `z = byteRun u Q [] y` via `recordedHandler z` and logs calls through `Explicit.verify_unobserved_with_slices` (`LogsWith H`), whereas `rev` fixes a total function `H` with `SHA H`, `TraceSound H t`, `OrderedStates t Q` and `Uncontested basisF t Q` (or `TraceConditions` in `emitted_ok_v2`), and `emitted_ok_v2` refers to `Code.aspis_r1_cost_probe...` (`Executes`) rather than `Explicit.*`.

Closing the predicate gap is straightforward engineering: `TopForward8` already proves the internal invariants needed to export `NodesOrd`, `StopsMinimal`, `StatementValid pub`, and `InputBytesMatch`, which would align both directions onto `WireAcceptance` under a common `SHA H` / `TraceConditions` interface.

## 3. Allocation premises at `120 / 64 / 60` quintics (CONFIRMED)

Inspecting the pinned `AspisV2/Funs.lean` (`d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1`) confirms that `alloc.vec.Vec.try_reserve_exact` appears once in the entire file (line 3307, inside `aspis_core.r0.heap.filled`). Within the call graph of `verify_unobserved_with_slices`, `aspis_core.r0.heap.filled` is called at exactly three sites, all for element type `Quintic` (20 bytes each):

| Call site in `AspisV2/Funs.lean` | Caller | Size (quintics) | Payload bytes |
|---|---|---:|---:|
| Line 38500 (called from lines 38597, 38797) | `decode_f_slice` via `read_state_f5` / `read_state_f5_with_slices` (`4 * COLS`) | 120 | 2,400 |
| Lines 25758–25760 | `f5w24_one_tx.equality_tables_f5` | 64 | 1,280 |
| Lines 27570–27572 | `f5w24_weights.PointWeightsF5W24.new` | 60 | 1,200 |

In `TopReverse.lean`, `(alloc : VerifierAllocations)` is an explicit, named parameter that unfolds to `Reservation 120#usize ∧ Reservation 64#usize ∧ Reservation 60#usize` (`probe_allocations_exact` in [AuditStatements.lean](refine/rev/Referee/AuditStatements.lean)), with no hidden assumption. Note that `fwd8` does not need `Reservation 120#usize` as a premise only because forward soundness starts from a verifier call where `decode_f_slice` has already returned `Ok` (the comment in `fwd8/DecoderBridge.lean:472` calling `120#usize` "unused" is inaccurate; the verifier executes it, and the reverse direction must assume it succeeds). Because Aeneas models `Vec.push`, `Vec.with_capacity` and `Box.new` as infallible and drops vector capacity, `VerifierAllocations` does not bound total Solana heap consumption across `encode_public_bytes`, scratch space or geometry vectors, matching the disclosure in [REVERSE.md](REVERSE.md).

## 4. Lane-2 vs lane-0 native fixture investigation (CONFIRMED)

This is a **fixture-generation bug** in the standalone native test driver [v2_record_fixture.rs](v2_record_fixture.rs) (lines 726 and 743) combined with a real **inner-verifier versus on-chain-adapter validation boundary**. It is not a prover/verifier disagreement, and it is not harmless on-chain:

- **Fixture-generation bug.** Lines 726 and 743 of [v2_record_fixture.rs](v2_record_fixture.rs) pass a hardcoded `output_lane = 2` to `build_transfer_trace_24` and `build_withdrawal_trace_24` (the same hardcoded constant appears in earlier native test scripts such as `f5w24_fixture.rs` and `f5w24_diff.rs`). By contrast, the signed LiteSVM drivers ([v2_record_negative.rs](v2_record_negative.rs) line 248, [v2_worst_cu.rs](v2_worst_cu.rs) line 317, and `f5w24_matrix`) compute `pair_forest_output_lane_24(&nullifier)` properly. For the deterministic withdrawal RNG seed in `v2_record_fixture.rs`, we measured `nullifier[0] = 2,068,612,944`, so `nullifier[0] & 7 = 0`, contradicting byte 324 (`output_lane = 2`) of the generated `public_bytes`.
- **Standalone inner verifier accepts the lane-2 fixture (reproduced).** Running the unmodified pinned release binary `v2_record_fixture` (`dd1569d2...`) on `BUILD_HOST` in a capped scope (`MemoryHigh=1G`, `MemoryMax=2G`, `MemorySwapMax=0`) succeeded in `5.74` s (`42,524` KiB peak RSS, `0` swaps), producing proof SHA-256 `ff9f2200b2728b138e9247c6454224cc5fdd6223f20bfb113e806f8892e790cf`, `1,290` SHA-256 calls (`110,151` bytes), and `672/672` mutation rejections. Both `build_withdrawal_trace_24` and `verify_unobserved_with_slices` (`terminal_f5w24` -> `validate_transition_24`, `AspisV2/Funs.lean`, lines 32523–32558) omit the check `transition.output_lane == pair_forest_output_lane_24(&payment.nullifier())` (and `checkpoint_sequence == anchor_sequence`). Because both prover and standalone inner verifier hash `stmt.transition.output_lane` identically into the initial transcript state, the standalone inner verifier accepts the lane-2 proof when paired with its lane-2 statement, and rejects it if paired with a canonical lane-0 statement.
- **On-chain pinned verifier program rejects the lane-2 fixture.** In the pinned SBF verifier program (`86bd5702...`), the entrypoint `r1_pool_adapter_w24::process_w24` ([f5h_settlement.py](f5h_settlement.py), lines 740–746; `AspisV2/Funs.lean`, lines 51812–51825) computes `pair_forest_output_lane_24(&req.payment.nullifier())` and returns `ProgramError::InvalidInstructionData` whenever `req.output_lane != expected_lane` or `req.payment.anchor_sequence() != req.checkpoint_sequence`, before invoking `verify_unobserved_with_slices`. `PairForestTerminalStatement24::validate()` ([f5h_settlement.py](f5h_settlement.py), lines 179–185) and the pool program `pair_forest_w24.rs` ([f5h_settlement.py](f5h_settlement.py), lines 1231–1235) enforce the same check.
- **Should it reject, and secondary gaps.** The on-chain verifier ELF (`86bd5702...`) should reject a lane-2 fixture whose nullifier selects lane 0, and its code does so in `process_w24`. The standalone inner verifier `verify_unobserved_with_slices` relies on its caller (on-chain `process_w24`, and in Lean the `InputBytesMatch` / `PublicMatch` premise against `P10/Public.lean:43`) to enforce canonical lane derivation. Two minor follow-ups for any future `V2-PIN-2` are replacing the hardcoded `2` in `v2_record_fixture.rs` with `pair_forest_output_lane_24(&nullifier)` and adding dedicated signed LiteSVM negative tests in `v2_record_negative.rs` for mismatched `req.output_lane` and `req.checkpoint_sequence` (currently absent from the 61-test suite).

## 5. Independent reproduction of `672` mutations and `1,254` ordered SHA-256 requests (CONFIRMED)

On `BUILD_HOST`, using a fresh copy of the pinned `V2-PIN-1` release executable `v2_record_fixture` (`dd1569d236f9897ba1c6974f390dd15b97bd8b5ac8922c7ca86f9a8190cbb716`) inside a new sibling directory and a standalone `ptrace` harness (`MemoryHigh=1G`, `MemoryMax=2G`, `MemorySwapMax=0`), we intercepted `build_withdrawal_trace_24` (confirming incoming register `r9 = 2`, patching `r9 = 0`) and recorded every call to `<CountingDigest as Digest32>::digest_into` during `verify_unobserved`:

- **Measured native output:** exit `0`, wall time `5.72` s, peak RSS `42,600` KiB, `0` swaps; `attempt=0`, `used_sibs=[327,327,287]/[347, 347, 307]`, `mutations=672/672`, proof SHA-256 `f4725dc30cf8b86333ab82701fe196239e03fbe3a24309196832283a9ed4d923`.
- **Measured SHA-256 request sequence:** `1,254` calls (`190` transcript, `63` leaves, `1,001` parents), `107,775` total input bytes, lower-case hex-line file SHA-256 `b780a12c8619b831d1823ab155645c0e69052359821d4914116a9d6ab98fd314`.
- **Independent Python replay:** running `python3 -B docs/v2-128/refine/rev/check_fixture.py` locally matched the exact proof hash, all `1,254` ordered SHA-256 requests (`b780a12c...`), `86` state producers, `104` coin reservations, the 21 scan-ordered queries, all three Merkle multiproofs, both folds, the residual, final product and 33-lane semantic endpoint.

## 6. Clean Lean recompilation and `#print axioms` audit (CONFIRMED)

All 16 committed files in `docs/v2-128/refine/rev/` were recompiled from an empty `lib/rev/` object directory on `BUILD_HOST` using Lean `4.36.0-rc2` (`b35cb10cf2ce`), one file per capped scope (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `lake env lean -j1 -M7000 -DElab.async=false`), against both the worker's `FunsExternal.lean` (`ba86a34a...`) and `fwd8`'s nine-definition `library4.py` `FunsExternal.lean` (`85c5228c...`), plus both referee probe files in [refine/rev/Referee/](refine/rev/Referee/). Every target exited `0` with `0` errors, `0` `sorry` and `0` swaps.

| Target | Exit | Wall (s) (`ba86a34a`) | Peak RSS (KiB) | Wall (s) (`85c5228c`) | Source SHA-256 prefix |
|---|---:|---:|---:|---:|---|
| `rev/QueryOrderModel.lean` | 0 | 7.71 | 4,314,180 | 7.72 | `a5220b700623` |
| `rev/FixtureScan.lean` | 0 | 2.50 | 4,256,612 | 2.91 | `e393ad584244` |
| `rev/SoundTransport.lean` | 0 | 9.55 | 4,334,112 | 9.95 | `4969e66ae2ce` |
| `rev/ScanExecutable.lean` | 0 | 2.22 | 4,250,328 | 2.03 | `51ad869931be` |
| `rev/RevFormat.lean` | 0 | 2.66 | 4,277,040 | 2.43 | `aa694c7d1bf2` |
| `rev/RevSort.lean` | 0 | 2.54 | 4,145,844 | 2.57 | `ec205649f216` |
| `rev/RevSweep.lean` | 0 | 2.18 | 4,249,636 | 1.96 | `ec238295bbf8` |
| `rev/RevParents.lean` | 0 | 1.89 | 4,243,908 | 1.71 | `56f8281bf111` |
| `rev/RevLeaves.lean` | 0 | 2.31 | 4,258,712 | 2.00 | `66b8e4cac206` |
| `rev/RevSemantic.lean` | 0 | 26.43 | 5,237,892 | 22.30 | `4ca1fd4a2450` |
| `rev/RevPrep.lean` | 0 | 9.22 | 4,336,912 | 7.29 | `2c875606a460` |
| `rev/RevRelations.lean` | 0 | 13.58 | 4,435,980 | 10.73 | `a7a504d4b9d4` |
| `rev/RevFinal.lean` | 0 | 6.54 | 4,361,936 | 5.81 | `c75c58a797c8` |
| `rev/RevMerkle.lean` | 0 | 2.54 | 4,280,588 | 2.35 | `fe19173796ac` |
| `rev/TopReverse.lean` | 0 | 2.03 | 4,269,264 | 1.91 | `d45fd42ff973` |
| `rev/WireBound.lean` | 0 | 1.92 | 4,264,516 | 1.83 | `49560f22912b` |
| `rev/Referee/AuditStatements.lean` | 0 | 1.71 | 4,265,784 | n/a | `4ebc53018c28` |
| `rev/Referee/ForwardReverseCompare.lean` | 0 | n/a | 4,323,392 | 2.01 | `8e5215389b56` |

All 16 source hashes match the committed `.receipt` files in `docs/v2-128/refine/rev/`. Total clean wall time across the 16 modules was `95.82` s (peak `5,237,892` KiB, `0` swaps) under `ba86a34a...` and `85.50` s (peak `5,245,804` KiB, `0` swaps) under `85c5228c...`. Axiom audits confirmed `[propext, Classical.choice, Quot.sound]` only for `WireBound.wire_bound`, `wireMiss_included`, `SoundTransport.v2_online_byteOracle_scanOrder`, `ScanExecutable.scanNumbers_order` and `FixtureScan.withdrawal_scan`, and the 3 standard axioms plus the 9 external declarations (`solana_hash.Hash`, `solana_sha256_hasher.hashv`, `solana_hash.Hash.to_bytes`, `alloc.collections.TryReserveError`, `alloc.vec.Vec.try_reserve_exact`, `core.mem.drop`, `alloc.vec.Vec.as_slice`, `core.array.Array.map`, `core.slice.Slice.as_chunks`) for `verifier_ok_of_wire` and `emitted_ok_v2`, collapsing to the 5 hash/allocation axioms under `library4.py`.

## Ranked findings

1. **Medium: forward and reverse acceptance predicates do not match (`iff` remains open).** `fwd8`'s `orderedScaledOnlineAccepted` omits `NodesOrd` and `StopsMinimal`, and the two theorems differ on `StatementValid pub`, `InputBytesMatch` vs `PublicMatch`, `Reservation 120#usize`, and oracle/operational interfaces. Strengthening `TopForward8` to export `NodesOrd`, `StopsMinimal`, `StatementValid pub` and `InputBytesMatch` would allow an explicit biconditional on `WireAcceptance` under a shared `SHA H` and `TraceConditions` hypothesis.
2. **Low: standalone inner verifier omits `output_lane` and `checkpoint_sequence` validation, exposing a fixture bug in `v2_record_fixture.rs`.** `v2_record_fixture.rs` hardcodes `output_lane = 2` where `nullifier[0] & 7 = 0`. On-chain `r1_pool_adapter_w24::process_w24` (`86bd5702...`) and `pair_forest_w24` reject mismatched `output_lane`, whereas `verify_unobserved_with_slices` alone accepts a lane-2 proof when given a matching lane-2 statement, and `v2_record_negative.rs` lacks dedicated signed LiteSVM negative tests for mismatched `output_lane` and `checkpoint_sequence`. Any Rust change requires `V2-PIN-2`.
3. **Low: executable non-vacuity only for the full payment.** Lean proves the 3-block query scan in [FixtureScan.lean](refine/rev/FixtureScan.lean), while full end-to-end satisfaction of `WireAcceptance` across all `1,254` SHA-256 requests is checked in Python by [check_fixture.py](refine/rev/check_fixture.py).

## Where this comes from

All checks ran against `V2-PIN-1` (`bash docs/v2-128/pin_check.sh .` passed `28/28` locally and `43/43` against `BUILD_HOST` emitted artefacts, verifying verifier ELF `86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d` and `AspisV2/Funs.lean` `d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1`) on branch `v2-128-revref` from merge base `7ebdb945967`. Lean builds and native `ptrace` reproductions ran on `BUILD_USER@BUILD_HOST` in isolated sibling directories inside `systemd-run --user --scope` with `MemorySwapMax=0`. Referee probes and receipts live in [docs/v2-128/refine/rev/Referee/](refine/rev/Referee/).
