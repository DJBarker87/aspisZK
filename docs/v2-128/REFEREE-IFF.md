# Independent referee report on the V2 verifier equivalence (`IFF`)

Verdict: **ACCEPT-WITH-SCOPE**

Target not yet established for the overall Aspis V2 objective of more than 128 bits of classical attack-work security without grinding within 1,300,000 CU for single-transaction verification and pool settlement after proof staging. In the audited probability bounds, the quadratic random-oracle collision term `J(Q) = (3Q^2 + Q) / 2^257` crosses `1/2` near `Q ≈ 2^127.19`, and establishing the full release contract also requires multi-submission campaign accounting with Poseidon2 assumptions, prover privacy refinement, Pool funds-preservation closure on the `V2-PIN-2` emission, and correspondence across Charon, Aeneas, the nine-definition Rust standard-library model, the SBF compiler, and Solana runtime syscalls.

This report audits [IFF.md](IFF.md) and the six Lean modules in [docs/v2-128/refine/iff/](refine/iff/) against the pinned `V2-PIN-2` and `V2-PIN-1` verifier of record (rewritten SBF v3 ELF `86bd5702`, strict Aeneas emission `AspisV2/Funs.lean` `d43f8547`, nine-definition `library4.py` `FunsExternal.lean` `85c5228c`). Both `pin_check2.sh` (`33/33`) and `pin_check.sh` (`28/28`) passed before inspection began. All six modules under `refine/iff/` recompiled cleanly from an empty object directory on `BUILD_HOST` with zero errors, zero warnings, zero swaps, and 64 of 64 axiom reports identical to [axioms.tsv](refine/iff/axioms.tsv). Independent Lean probes in [IffProbe.lean](refine/iff/Referee/IffProbe.lean) and [BchDischargeProbe.lean](refine/iff/Referee/BchDischargeProbe.lean) verified the five audit items below.

The scope qualification reflects two precise boundaries in the proved theorems. First, the pointwise biconditionals hold for every proof slice `b` and every clean trace `z` satisfying `CleanTrace Q z`; dirty or colliding traces lie outside the pointwise equivalence and are absorbed into the collision term `J(Q)` inside the soundness bounds, while linking `recordedHandler z` to the host Solana syscall `V2.Refine.sha` requires `SHA H` and `TraceSound H z` (`verify_iff_model_all_interfaces`). Second, on the concrete lane-0 withdrawal fixture (`withdrawal.bin`), Lean proves `CommonCaller`, `Payment.validate`, the unique unsorted query order `fixtureOrd`, and the three-block `StopsMinimal` scan boundary, whereas full 1,254-request satisfaction of `ModelAccepted` is checked externally in Python and native Rust, and `VerifierAllocations` remains an external assumption because `alloc.vec.Vec.try_reserve_exact` is an uninterpreted declaration in Lean.

## Summary of checks

| Item | Question audited | Rating | Key evidence |
|---|---|---|---|
| 1 | Full signatures of the five headline theorems; genuine iff for arbitrary proofs and clean oracle logs; definitional identity of `pureDispatch`; genuine elimination of `solana_hash` axioms | **CONFIRMED** | [IffProbe.lean](refine/iff/Referee/IffProbe.lean): `#check` dumps, cone/axiom audit, `probe_pureDispatch_defeq`, `probe_rejects_wrong_length_any`, `probe_rejects_fixture_proof_on_empty_trace`, `probe_from_publicMatch_rejects_invalid_pub` |
| 2 | `ModelAccepted` is not strengthened relative to `REFEREE-REFINE-4` and `REFEREE-REVERSE`, and `wireMiss_iff_exact` binds it to the soundness bound without loss | **CONFIRMED** | [IffProbe.lean](refine/iff/Referee/IffProbe.lean): `probe_modelAccepted_defeq_rev`, `probe_wireMiss_iff_exact`, `probe_verifierWireFailure_implies_wireMiss_on_clean`, `probe_modelExtracts_implies_fwd8_extractsAt`, `probe_adaptiveIffFailure_from_publicMatch_bound` |
| 3 | `V2.Sound.Geom.v2_proximity` (`bchlink`, `REFEREE-BCHLINK` ACCEPT) discharges `BCH25_Theorem_4_6 G` on every soundness bound with unchanged conclusions | **CONFIRMED** | [BchDischargeProbe.lean](refine/iff/Referee/BchDischargeProbe.lean): 8 of 8 exact `pp.all` binder and conclusion matches, zero `BCH25_Theorem_4_6` occurrences, zero `solana_hash` axioms |
| 4 | Non-vacuity on the lane-0 withdrawal fixture is genuine | **PARTIAL** | Lean genuinely proves `CommonCaller`, `Payment.validate`, `fixtureOrd`, and 3-block `StopsMinimal` scan on pinned `withdrawal.bin`; full 1,254-request satisfaction of `ModelAccepted` rests on `check_fixture.py` (reproduced) and native Rust, and `VerifierAllocations` is an external axiom |
| 5 | Clean recompilation of `refine/iff/*` from an empty object directory in capped zero-swap scopes and `#print axioms` audit | **CONFIRMED** | 6 of 6 modules + 2 probes exit 0, 0 swaps, 0 warnings, 64 of 64 axiom lines identical to [axioms.tsv](refine/iff/axioms.tsv) |

## 1. Full statements, genuine equivalence, `pureDispatch`, and `solana_hash` elimination (CONFIRMED)

Running `#check` inside [IffProbe.lean](refine/iff/Referee/IffProbe.lean) against the clean-room build printed the complete Lean `4.36.0-rc2` signatures of all five declarations verbatim (proved):

```lean
@verify_iff_model_recorded_pure : ∀ {Q : ℕ} {pub : PairForestTerminalStatement24}
  {o : Option CanonicalPublicSlices} {pay : Payment.Public} {env : Envelope}
  {b : Slice U8} {s : SolanaDigest} {z : Exchange.Trace},
  VerifierAllocations →
    CommonCaller pub o pay env →
      CleanTrace Q z →
        (verify_unobserved_with_slices (pureDispatch (recordedHandler z)) pub o b s =
            Result.ok (core.result.Result.Ok ()) ↔
          ModelAccepted pay env Q z (bytes ↑b))

@verify_iff_model_from_publicMatch_pure : ∀ {Q : ℕ} {pub : PairForestTerminalStatement24}
  {o : Option CanonicalPublicSlices} {pay : Payment.Public} {env : Envelope}
  {b : Slice U8} {s : SolanaDigest} {z : Exchange.Trace},
  VerifierAllocations →
    PublicMatch pub o (publicBytes pay env) →
      StatementMatch pub pay.toStatement →
        CleanTrace Q z →
          (verify_unobserved_with_slices (pureDispatch (recordedHandler z)) pub o b s =
              Result.ok (core.result.Result.Ok ()) ↔
            StatementValid pub ∧ InputBytesMatch pub o (publicBytes pay env) ∧
              ModelAccepted pay env Q z (bytes ↑b))

@verify_iff_model_all_interfaces : ∀ {Q : ℕ} {H : Bytes → Block},
  SHA H →
    ∀ {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
      {pay : Payment.Public} {env : Envelope} {b : Slice U8} {s : SolanaDigest}
      {z : Exchange.Trace},
      VerifierAllocations →
        CommonCaller pub o pay env →
          TraceSound H z →
            CleanTrace Q z →
              (verify_unobserved_with_slices (dispatch (recordedHandler z)) pub o b s =
                    Result.ok (core.result.Result.Ok ()) ↔
                  ModelAccepted pay env Q z (bytes ↑b)) ∧
                (verify_unobserved_with_slices sha pub o b s = Result.ok (core.result.Result.Ok ()) ∧
                      TraceContains z (value ∘ H) (Requests pub o b s H) ↔
                    ModelAccepted pay env Q z (bytes ↑b)) ∧
                  ((∃ ps,
                        Executes (Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
                            pub o b s) ps (Result.ok (core.result.Result.Ok ())) ∧
                          TraceContains z (value ∘ H) (List.map keyBytes ps)) ↔
                      ModelAccepted pay env Q z (bytes ↑b)) ∧
                    ((∃ ps,
                        LogsWith H (Explicit.verify_unobserved_with_slices pub o b s) ps
                            (Result.ok (core.result.Result.Ok ())) ∧
                          TraceContains z (value ∘ H) (List.map keyBytes ps)) ↔
                      ModelAccepted pay env Q z (bytes ↑b))

iff_soundness_bound : ∀ (pay : Payment.Public) (env : Envelope),
  VerifierAllocations →
    ∀ (u : User),
      BCH25_Theorem_4_6 G →
        ∀ (Q : ℕ),
          prob (Sound.event fun y => VerifierWireFailure pay env Q (byteRun u Q [] y)) ≤
            ↑Q * (factor * readLimit) + J Q

iff_adaptive_soundness_bound : ∀ (pay : Payment.Public),
  VerifierAllocations →
    ∀ (u : User),
      BCH25_Theorem_4_6 G →
        ∀ (Q : ℕ),
          prob (Sound.event fun y => AdaptiveIffFailure pay Q (byteRun u Q [] y)) ≤
            ↑Q * (factor * readLimit) + J Q
```

The biconditional holds genuinely for every proof slice `b : Slice U8` and every trace `z` satisfying `CleanTrace Q z`, with no acceptance precondition and no restriction to any fixture (proved). In [IffProbe.lean](refine/iff/Referee/IffProbe.lean), `probe_cleanTrace_empty` proves `CleanTrace 0 []` and `probe_cleanTrace_nonempty_unrelated` proves `CleanTrace 1 [([0xaa], d)]` for arbitrary digest `d`, confirming that `CleanTrace` holds on empty and non-empty rejecting traces. `probe_rejects_wrong_length_any` proves that for every `b` with `b.val.length ≠ 65372`, every clean trace `z`, and every caller meeting `CommonCaller`, both sides of `verify_iff_model_recorded_pure` are false. `probe_rejects_fixture_proof_on_empty_trace` proves that even the valid 65,372-byte fixture proof fails both sides against `[]`. `probe_from_publicMatch_rejects_invalid_pub` constructs an invalid statement (`live_snapshot.pool = 0 ≠ payment.pool`, violating `validate_transition_24` and hence `StatementValid`) that still satisfies `PublicMatch` and `StatementMatch`, and proves both sides of `verify_iff_model_from_publicMatch_pure` are false for every `b` and clean trace `z`. Conversely, `probe_dirty_trace_outside_cleanTrace` verifies that an inconsistent trace `[([0xaa], 0), ([0xaa], 1)]` violates `CleanTrace 2`, marking the exact boundary of the pointwise equivalence; in `iff_soundness_bound` and `iff_adaptive_soundness_bound`, traces that admit no clean `Exchange.Lift` fall inside the uncovered set bounded by `J(Q)`.

On `pureDispatch` and the elimination of `solana_hash` axioms, `probe_pureDispatch_defeq` proves by reflexivity (`rfl`) that `pureDispatch d = V2.Refine.dispatch d` for every handler `d`, that `pureDispatch V2.Refine.syscall = V2.Refine.sha`, and that `verify_unobserved_with_slices (pureDispatch (recordedHandler z)) pub o b s` is definitionally identical to `verify_unobserved_with_slices (V2.Refine.dispatch (recordedHandler z)) pub o b s`. The function `verify_unobserved_with_slices` is the exact untouched Aeneas emission in `AspisV2/Funs.lean` (`d43f8547`). The three `solana_hash` axioms are genuinely eliminated from the `recordedHandler z` theorems rather than restricted away. First, `Dispatch.lean` defined `dispatch d` via struct update `{ sha with digest := ..., digest_into := ... }`, which carried a dead syntactic projection `sha.coremarkerCopyInst` that reduces definitionally to `SolanaDigest.Insts.CoreMarkerCopy`; `pureDispatch` supplies `SolanaDigest.Insts.CoreMarkerCopy` directly. Second, `OracleIff.lean` abstracts `solana_hash.Hash`, `solana_hash.Hash.to_bytes`, and `solana_sha256_hasher.hashv` over an arbitrary function `oracle : Bytes → Block` across 614 transitive constants and submits every resulting inductive, definition, and theorem to the Lean kernel (verified by `ORACLE ABSTRACTION OK` in [IffProbe.lean](refine/iff/Referee/IffProbe.lean)), and `TopIff.lean` instantiates that parametric proof at `completion z` for arbitrary consistent `z`. Consequently, all nine `_pure` and `iff_*_soundness_bound*` declarations depend solely on `[propext, Classical.choice, Quot.sound, alloc.collections.TryReserveError, alloc.vec.Vec.try_reserve_exact]`. Connecting `recordedHandler z` to the host Solana syscall `V2.Refine.sha` (`SolanaDigest.Insts.Aspis_coreDigestDigest32`) is proved in `verify_iff_model_all_interfaces`, which takes `SHA H` and `TraceSound H z` and retains the three `solana_hash` axioms because `sha` appears in its statement.

Our transitive constant-cone traversal in [IffProbe.lean](refine/iff/Referee/IffProbe.lean) confirmed that all five headline theorems (`44,921` to `47,753` constants) contain `verify_unobserved_with_slices`, `Rev.WireAcceptance`, `v2Geometry`, `v2ScaledLayout`, `v2EquivFDec`, and `v2PackingDec` (plus `v2Codes` on the soundness bounds), and contain zero references to `QueryOrderAligned`, `GeometryLineMatch`, or `emitted_accepts_v2`. Both `LayoutOpeningMatch` and `RO.fill` enter the cone solely through the reverse-direction proofs: `LayoutOpeningMatch` is discharged unconditionally by the proved theorem `Rev.v2Layout_openingMatch`, and `RO.fill` appears solely inside `Rev.fillScaled` (which applies `scaleMessages` and is definitionally equal to `Fwd8.scaledFill v2ScaledLayout`) and `Rev.relations_rev_v2`.

## 2. Predicate identity with `REFEREE-REFINE-4` and `REFEREE-REVERSE`, and lossless `wireMiss` binding (CONFIRMED)

Relative to [REFEREE-REVERSE.md](REFEREE-REVERSE.md), `probe_modelAccepted_defeq_rev` verifies by `Iff.rfl` that `ModelAccepted pay env Q z x` is definitionally the existential closure of `Rev.WireAcceptance log success leaves pay env x claims stops`, with zero strengthening or added conditions.

Relative to [REFEREE-REFINE-4.md](REFEREE-REFINE-4.md), `fwd8`'s `orderedScaledOnlineAccepted` omitted `StopsMinimal` and `NodesOrd`, which [REFEREE-REVERSE.md](REFEREE-REVERSE.md) proved are genuinely enforced by the verifier. `ForwardExport.lean` strengthens the forward implication so that verifier acceptance exports `StatementValid`, `InputBytesMatch`, `StopsMinimal`, and `NodesOrd` in addition to the scaled scan-ordered acceptance checks, closing all five mismatches catalogued in `REFEREE-REVERSE`. On the extraction side, `probe_modelExtracts_implies_fwd8_extractsAt` proves that `ModelExtracts pay env Q z x` implies `∃ cl lines, ExtractsAt pay env Q z x cl lines`, so the failure predicate `¬ ModelExtracts` inside `VerifierWireFailure` and `AdaptiveIffFailure` is at least as broad as `fwd8`'s `¬ ∃ cl lines, ExtractsAt ...`. In addition, `AdaptiveIffFailure` uses `CommonCaller` (`InputBytesMatch ∧ StatementValid ∧ StatementMatch`) where `Fwd8.AdaptiveFailure` used `PublicMatch ∧ StatementMatch`; `probe_adaptiveIffFailure_from_publicMatch_bound` proves that weakening `CommonCaller` back to `PublicMatch ∧ StatementMatch` inside `AdaptiveIffFailureFromPublicMatch` yields the exact same bound `Q * (RO.factor * readLimit) + J Q` with zero `solana_hash` axioms, establishing that `CommonCaller` imposes no restriction on the soundness bound.

For the soundness binding, `wireMiss_iff_exact` holds by `Iff.rfl` (`TopIff.lean:334`), verifying that `Rev.wireMiss` is literally the non-extractability event of a `WireAcceptance` witness. Furthermore, `probe_verifierWireFailure_implies_wireMiss_on_clean` proves that on any clean trace `z` under `VerifierAllocations`, `VerifierWireFailure pay env Q z` implies `Rev.wireMiss pay env Q z`, and both `iff_soundness_bound` and `iff_adaptive_soundness_bound` (with their `< 1 / 2^37` at `Q = 2^96` and `< 2 / 5` at `Q = 2^127` corollaries) match `Rev.wire_bound` and `Fwd8.adaptive_failure_bound` with zero numerical loss.

## 3. Discharge of `BCH25_Theorem_4_6 G` via `V2.Sound.Geom.v2_proximity` (CONFIRMED)

In the standalone referee probe [BchDischargeProbe.lean](refine/iff/Referee/BchDischargeProbe.lean), compiled in a capped zero-swap scope against our clean `iff/*.olean` build and the independently compiled `BCHLink.Proximity` library from [REFEREE-BCHLINK.md](REFEREE-BCHLINK.md) (`2.20` s wall time, `4,490,568` KiB peak RSS, `0` swaps, `0` warnings, measured), we applied `V2.Sound.Geom.v2_proximity` directly to all six soundness bounds in `TopIff.lean` and both fixture bounds in `NonVacuity.lean`:

- `iff_soundness_bound` (`pp.all` remainder `1,219` bytes), `iff_adaptive_soundness_bound` (`1,165` bytes);
- `iff_soundness_bound_at_2_96` (`6,110` bytes), `iff_soundness_bound_at_2_127` (`5,932` bytes);
- `iff_adaptive_soundness_bound_at_2_96` (`6,054` bytes), `iff_adaptive_soundness_bound_at_2_127` (`5,876` bytes);
- `fixture_soundness_bound_at_2_96` (`6,081` bytes), `fixture_soundness_bound_at_2_127` (`5,903` bytes).

For all eight pairs, the Lean metaprogram verified exact expression and `pp.all` equality between the `BCH25_Theorem_4_6 G` binder and the type of `V2.Sound.Geom.v2_proximity`, exact `pp.all` equality between the original signature with that binder stripped and the discharged `*_proved` theorem, zero occurrences of `V2.Sound.BCH25_Theorem_4_6` anywhere in the discharged theorem types, and `#print axioms` listing only `[propext, Classical.choice, Quot.sound, alloc.collections.TryReserveError, alloc.vec.Vec.try_reserve_exact]` (proved, zero `solana_hash` axioms, zero `sorryAx`).

## 4. Non-vacuity on the lane-0 withdrawal fixture (PARTIAL)

Static inspection and [IffProbe.lean](refine/iff/Referee/IffProbe.lean) confirm that [NonVacuity.lean](refine/iff/NonVacuity.lean) genuinely loads the pinned 67,489-byte lane-0 fixture `docs/v2-128/refine/rev/withdrawal.bin` at elaboration time (public bytes SHA-256 `f38d74b0b7376deb990a7603304f6e72be20225308a10e233c1da6f1856532fa`, claims SHA-256 `93592ea6d488f4f1d513c25a4a0f47a706b24dfa4119e46604bf183c60f0d5dc`, proof bytes SHA-256 `f4725dc30cf8b86333ab82701fe196239e03fbe3a24309196832283a9ed4d923`, measured) and proves inside Lean without `sorry` or `native_decide`:

- `fixture_payment_validate`, `fixture_statementValid`, `fixture_statementMatch`, `fixture_publicBytes_eq`, `fixture_publicMatch_slices`, `fixture_inputBytesMatch_slices`, and `fixture_commonCaller` (standard Lean axioms only; plus `probe_fixture_encode_public_bytes_exists` confirms `encode_public_bytes fixturePub` succeeds for the `o = none` path);
- `fixture_order_unique`, `fixture_order_eq_rev_indices`, and `fixture_order_not_sorted` (uniquely pinning the 21 unsorted fibres matching `Rev.Withdrawal.indices`, with `1484042 > 1135989`, standard Lean axioms only);
- `fixture_stopsMinimal_scan` (proving `7 < 21`, `15 < 21`, and `21 = 21` at `stops.scan = 2` on `Rev.Withdrawal.blocks`, standard Lean axioms only);
- `fixture_verify_iff_model_recorded_pure`, `fixture_soundness_bound_at_2_96`, and `fixture_soundness_bound_at_2_127` (discharging `CommonCaller` with zero `solana_hash` axioms).

Two non-vacuity pieces remain outside Lean, which is why this item is rated **PARTIAL**. First, `NonVacuity.lean` does not construct an explicit 1,254-entry `Exchange.Trace` witness `z` inside Lean proving `∃ Q z, CleanTrace Q z ∧ ModelAccepted fixturePay fixtureEnv Q z fixtureProofBytes`; it proves that the caller predicates, query-order hints, and three-block scan stopping condition are satisfiable on `withdrawal.bin`, whereas full end-to-end satisfaction of `WireAcceptance` across all 1,254 SHA-256 calls is checked externally by `python3 -B docs/v2-128/refine/rev/check_fixture.py` (re-executed locally, exit `0`, ordered request SHA-256 `b780a12c8619b831d1823ab155645c0e69052359821d4914116a9d6ab98fd314`, measured) and by the native Rust verification recorded in [REFEREE-REVERSE.md](REFEREE-REVERSE.md). Second, `VerifierAllocations` cannot be proved inside Lean because `alloc.vec.Vec.try_reserve_exact` is an external declaration. [IFF.md](IFF.md) discloses the Python check separately and does not claim an internal Lean witness for `ModelAccepted`, so there is no misrepresentation, only an inherent boundary on what Lean proves for the fixture.

## 5. Clean-room recompilation and `#print axioms` audit (CONFIRMED)

A static scan across all six files in `docs/v2-128/refine/iff/*.lean` confirmed exact SHA-256 agreement with [runs.tsv](refine/iff/runs.tsv) and zero occurrences of `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `unsafe`, `implemented_by`, or `@[extern` outside comments (two `partial` declarations appear only in the private `run_cmd` metaprogram helpers `replaceHash` and `visit` in `OracleIff.lean`, never in any proved theorem).

On `BUILD_HOST`, we created a fresh sibling audit workspace with an empty `lib/` directory, verified upstream cache hashes against `V2-PIN-2` (`Aeneas.olean` `1847435c5582...`, `AspisV2/Funs.lean` `d43f85478bf9...`, nine-definition `FunsExternal.lean` `85c5228cd0f1...`, `Types.lean` `fd567f06e073...`, `TypesExternal.lean` `0319aaf1b8ec...`), confirmed no pre-existing `iff/*.olean` files existed anywhere on `LEAN_PATH`, synced the six source files and `withdrawal.bin` directly from this worktree, and compiled every module sequentially with `lake env lean -j1 -M7000 -DElab.async=false` (Lean `4.36.0-rc2`, `b35cb10c`) inside individual `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroups. All six modules and both referee probes exited `0` with `0` swaps and `0` warnings (measured; full receipts in [Referee/runs.tsv](refine/iff/Referee/runs.tsv)).

| Target (measured, empty `lib/`) | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Warnings | Source SHA-256 prefix |
|---|---:|---:|---:|---:|---:|---|
| `iff/InterfaceBridge.lean` | 0 | 4.49 | 4,381,168 | 0 | 0 | `9224a1d2cbf5` |
| `iff/ForwardExport.lean` | 0 | 11.29 | 4,531,744 | 0 | 0 | `0750eec7e997` |
| `iff/ReverseContains.lean` | 0 | 7.35 | 4,502,108 | 0 | 0 | `92bf384b59d9` |
| `iff/OracleIff.lean` | 0 | 56.55 | 6,072,700 | 0 | 0 | `c6015a67fbe9` |
| `iff/TopIff.lean` | 0 | 2.49 | 4,390,976 | 0 | 0 | `7d5d013176d6` |
| `iff/NonVacuity.lean` | 0 | 20.78 | 4,807,540 | 0 | 0 | `6f4270a6d34f` |
| `iff/Referee/IffProbe.lean` | 0 | 31.33 | 4,602,820 | 0 | 0 | `c0b4e5a42ad4` |
| `iff/Referee/BchDischargeProbe.lean` | 0 | 2.20 | 4,490,568 | 0 | 0 | `0c5ec322b434` |

Extracting all 64 `#print axioms` reports from the clean-room build logs and comparing them against [axioms.tsv](refine/iff/axioms.tsv) yielded `64/64` exact matches with `0` differences. Every pure helper, fixture predicate, and `wireMiss_iff_exact` uses only `[propext, Classical.choice, Quot.sound]`; `verify_iff_model_recorded_pure`, `verify_iff_model_from_publicMatch_pure`, `verify_iff_model_byteRun_pure`, `iff_soundness_bound`, `iff_adaptive_soundness_bound`, their four `2^96`/`2^127` corollaries, and all eight `BchDischargeProbe` `_proved` theorems use only `[propext, Classical.choice, Quot.sound, alloc.collections.TryReserveError, alloc.vec.Vec.try_reserve_exact]` with zero `solana_hash` axioms; and `verify_iff_model_all_interfaces` plus the `dispatch`-stated convenience aliases additionally list the three `solana_hash` declarations (`solana_hash.Hash`, `solana_hash.Hash.to_bytes`, `solana_sha256_hasher.hashv`).

## Ranked findings and remaining scope boundaries

No blocking defect was found in [IFF.md](IFF.md) or `docs/v2-128/refine/iff/*`. The remaining scope limits and minor items are ranked below.

1. **Overall >128-bit classical security contract (Scope limit, target not yet established).** As noted above and in [IFF.md](IFF.md), the proved byte-oracle bound crosses `1/2` near `Q ≈ 2^127.19` due to `J(Q)`, and external obligations covering multi-submission campaign composition, Poseidon2 assumptions, prover privacy refinement, Pool funds preservation on `V2-PIN-2`, and the Rust-to-SBF runtime boundary remain outside `refine/iff/`.
2. **External acceptance witness for the lane-0 fixture (Low, Check 4 PARTIAL).** `NonVacuity.lean` proves `CommonCaller`, `Payment.validate`, `fixtureOrd`, and the 3-block `StopsMinimal` scan boundary inside Lean, whereas full 1,254-request satisfaction of `ModelAccepted` (`LHS = RHS = True`) is verified externally by `check_fixture.py` and native Rust, and `VerifierAllocations` cannot be discharged inside Lean.
3. **Pointwise `iff` restricted to clean traces (`CleanTrace Q z`) and `recordedHandler` vs host `sha` (Scope limit, already disclosed).** Dirty/colliding traces lie outside the pointwise biconditional and are accounted for probabilistically inside `J(Q)` in the soundness bounds. Connecting `pureDispatch (recordedHandler z)` to the host Solana syscall `V2.Refine.sha` requires `SHA H` and `TraceSound H z` (`verify_iff_model_all_interfaces`).
4. **Unlinked `BCH25_Theorem_4_6 G` binder in `TopIff.lean` (Low, discharge verified).** `TopIff.lean` retains `BCH25_Theorem_4_6 G` as an explicit hypothesis; [BchDischargeProbe.lean](refine/iff/Referee/BchDischargeProbe.lean) confirms that `V2.Sound.Geom.v2_proximity` discharges it directly on all eight bounds with unchanged conclusions and zero `solana_hash` axioms. Integrating that link into `bchlink` (or a follow-up module) is a one-line step per theorem.
5. **Pin-checker coverage and focused cache build (Informational).** Both `pin_check2.sh` (`33/33`) and `pin_check.sh` (`28/28`) check top-level `refine/*runs.tsv` (`409` files) rather than `refine/iff/runs.tsv`, and this clean-room compilation reused the verified referee-built `fwd8`, `rev`, `bchlink`, `AspisV2`, Aeneas, and Mathlib `.olean` caches. A final release audit will still require one coherent rebuild of the full dependency closure and wiring `refine/iff/runs.tsv` into the pin checker.

## Where this comes from

This referee audit ran on branch `v2-128-iffref` at merge commit `1d951edcd86` against `V2-PIN-2` (`bash docs/v2-128/pin_check2.sh .` passed `33/33` and `bash docs/v2-128/pin_check.sh .` passed `28/28`, verifying base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, rewritten verifier ELF `86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d`, `AspisV2/Funs.lean` `d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1`, and `V2-PIN-2` Pool ELF `af42551c000e2e5a50204fdf8f72d8885a114831614e84a727cbb0968486f640`). Clean-room Lean `4.36.0-rc2` (`b35cb10cf2ce`) compilations and independent probes ran on `BUILD_USER@BUILD_HOST` in a new sibling directory inside individual `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroups with `0` swaps. Referee probes and receipts live in [docs/v2-128/refine/iff/Referee/](refine/iff/Referee/).
