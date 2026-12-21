# Independent adversarial referee report on `JOINT2.md`

**Verdict: ACCEPT-WITH-SCOPE.** I audited [JOINT2.md](JOINT2.md) and the 18 Lean modules in [docs/v2-128/joint/](joint/) at commit `36c07ce973c` (repairing [REFEREE-JOINT.md](REFEREE-JOINT.md) from base commit `0135d839706`) against candidate [V2-PIN-4](V2-PIN-4.md) and the joint-line gate [V2-PIN-5](V2-PIN-5.md). Both gate scripts passed before I began (`pin_check4.sh` 35/35 and `pin_check5.sh` 38/38, measured). A clean capped recompile from zero pre-existing `joint/*.olean` objects on `BUILD_HOST` succeeded for all 18 `joint` modules (`282.09` s summed wall time, `5,161,100` KiB peak RSS, `0` swaps, `0` warnings, `52/52` standard-axiom audits, measured), the unchanged [JointRefProbe.lean](jointref/JointRefProbe.lean) (`2.80` s, `5,037,908` KiB peak RSS, `6/6` standard axioms, measured), and a new adversarial probe [JointRefProbe2.lean](jointref/JointRefProbe2.lean) (`2.07` s, `5,034,672` KiB peak RSS, `6/6` standard axioms, measured).

All three core repairs move the line forward: `joint96` now uses the linear attack-work curve `workCurve level v = min 1 (v / 2^level)` with exact ideal-permutation companion `joint96_ideal`; `ReplayInstance.lean` verifies both real 65,372-byte PIN-4 proofs with full 24-level Poseidon2-24 Merkle folds, nonzero change (`363` and `76`), distinct nullifiers, distinct salts, and a non-trivial distinct-origin `Claim`; and `Witness96.lean` inhabits the exact type signatures of `joint96` and `joint96_ideal` at `n = h = m = 2^20`, `Q = 2^96`, `k = 2^40` modulo `jointCol` and `openCol`. Four concrete scope findings govern acceptance, including two quantitative mislabellings in [JOINT2.md](JOINT2.md) (Sections 1 and 3), the fact that `Example.lean` and `Settled.lean` remain unchanged so the original degeneracy probes still compile on them (Section 2), and the fact that `openCol` is an artifact of `Classical.choose` in `b3model/Bridge.lean:60` whose fixed-fallback ideal second-preimage rate is roughly `2^-310` (or `2^-290` over `2^20` keys) rather than `2^-155` (Section 3).

Target not yet established. Achieving more than 128 bits of classical security without grinding inside 1,300,000 CU for verification and pool settlement in one Solana transaction after proof staging requires discharging the obligations in Section 5.

## 1. Linear attack-work curve and exact recomputation

In [joint/Bound.lean](joint/Bound.lean) and [joint/Limits.lean](joint/Limits.lean), `joint96` replaces the superseded quadratic curve `birthday level v = min 1 ((v / 2^level)^2)` with the linear curve `workCurve level v = min 1 (v / 2^level)` wrapped in `cappedWork level`, and returns `price level`. The companion theorem `joint96_ideal` uses `crBound` and `saltCRBound` directly and returns `idealPrice`. I recomputed all values from exact Python `Fraction` arithmetic and verified `python3 -B docs/v2-128/joint/figures.py --check` (exit `0`, exact match against [joint/figures.tsv](joint/figures.tsv), calculated).

Every primary row in the table in [JOINT2.md](JOINT2.md) reproduces identically, together with the proved brackets in `prices` and the saturation exponents `Q_sat` (calculated):

| Curve at `Q = 2^96`, `n = h = m = 2^20`, `k = 2^40` | Five searches (`Σ`) | Joint bound (`L`) | `-log2(L)` | Work-normalised bits | Proved Lean cap (work bits) | `log2 Q_sat` |
|---|---:|---:|---:|---:|---:|---:|
| Linear `M = 128` (`price 128`) | `1.1641532182693491e-9` | `1.1689480744285756e-9` | `29.672142008` | `125.672142008` | `627574220/10^9/2^29` (`125.672142006`) | `125.593074` |
| Linear `M = 128` on 2 openings, ideal on 3 | `4.6566128730773966e-10` | `4.7045614346696609e-10` | `30.985220710` | `126.985220710` | calculated only | `126.622616` |
| Linear `M = 155` (`price 155`) | `8.6736173798840429e-18` | `4.7948648328438159e-12` | `37.601646992` | `133.601646992` | `659001300/10^9/2^37` (`133.601646784`) | `127.695390` |
| Linear `p^5` (`priceP5`) | `8.6736174000788821e-18` | `4.7948648328438361e-12` | `37.601646992` | `133.601646992` | `< (100000001/10^8) · workCurve 155` | `127.695390` |
| Ideal (`idealPrice`, `joint96_ideal`) | `4.6643616057829711e-35` | `4.7948561592264360e-12` | `37.601649602` | `133.601649602` | `659000014/10^9/2^37` (`133.601649599`) | `127.695390` |

My independent recomputation also confirms `2^155 / p^5 = 1.0000000023283064`, `(2^155 / p^5)^2 = 1.0000000046566129`, `saltCRBound(t + 6) / birthday 155 (t + 6) = 4.500000020954758`, `crBound(t + 4) / birthday 155 (t + 4) = 1.0000000046566129`, `crBound(t + 4) / workCurve 155 (t + 4) = 1.7347234840547443e-18` (`59.000` bits below), and `saltCRBound(t + 6) / workCurve 155 (t + 6) = 7.806255678246349e-18` (`56.830` bits below), all consistent with `ideal_le_linear155`, `idealPrice_le_price155`, `saltCRBound_vs_birthday155`, `crBound_vs_birthday155`, and `workCurve155_vs_p5` (proved and calculated).

Two reporting defects appear in the prose of [JOINT2.md](JOINT2.md) Section 1:

- Line 9 states `(including the sampling term D = 9.8220933000226538e-40, -log2 D = 129.581093269)`. In [joint/figures.tsv](joint/figures.tsv) and `b3model/grid.py`, `9.8220933000226538e-40` (`-log2 = 129.581093269`) is `coupling`, whereas the privacy/sampling term `D(n, Q)` is `6.2090038396499813e-40` (`-log2 D = 130.242761972`, calculated). The total `L` in the table is unaffected because `grid.py` sums both terms correctly.
- Line 21 describes `4.7948561490620406e-12` as the algebraic and recovery term. In `figures.tsv`, that value is `recovery = D + coupling + algebra + birthday + marked`, which already contains `D`, and `key = 1.0164395395450605e-20` is added separately to give `4.7948561592264360e-12` before adding the five searches.

In addition, `Example.lean` and `Settled.lean` still instantiate `ceiling (design level)` using the superseded quadratic `birthday level` curve rather than `workDesign level` (`probe2_example_still_quadratic`, proved).

## 2. PIN-4 replay instance and rerun of degeneracy probes

I checked [ReplayInstance.lean](joint/ReplayInstance.lean) and all nine Poseidon2-24 certificate modules (`ReplayStep1` through `ReplayStep3`, `ReplayEmpty0..1`, `ReplayPathA0..1`, `ReplayPathC0..1`) against commit `04c6181ea224057e652a7abdb7fd77b83e4b8309:docs/v2-128/pin4/chain-fixtures/` (measured). Both proof binaries match their `chain_summary.json` digests (`step2_transfer_A_to_R_C1.proof.bin` SHA-256 `1a8abaacd0eb3b0eb877b22e3b65c9283d8c975bdd1d499718bf6024c111d81b` and `step3_withdrawal_C1_to_C2.proof.bin` SHA-256 `049373489fd484fbaaec6b48352c1e292a56a8d3c4580fd30fe5fa80090db25c`, both `65,372` bytes exact), and all 15 limb arrays extracted from `ReplayStep1..3.lean`, `ReplayPathA1.lean`, and `ReplayPathC1.lean` (`sk`, `pk`, `pk2`, `dep`, `cmA`, `nfA`, `chg1`, `rec1`, `cmR`, `cmC1`, `nfB`, `chg2`, `cmC2`, `r0_root`, `r1_root`) match the fixture JSON files limb for limb (measured).

Inspection of [d1replay/TAccept.lean](d1replay/TAccept.lean) and [d1replay/WAccept.lean](d1replay/WAccept.lean) confirms that `D1Replay.acceptedPair.replay` invokes `parseProof`, `tScanTuple`/`wScanTuple`, `tNodes`/`wNodes`, semantic checks, distinctness checks, and final checks directly on the real `65,372`-byte proofs over the shared `2,535`-query trace `D1Replay.tr`. In `ReplayInstance.lean`, `fold_pathA` and `fold_pathC1` prove the full 24-level Poseidon2-24 Merkle folds to `D1Replay.transferAnchor` and `D1Replay.withdrawalAnchor` without `admitted` or `sorry`, and `probe2_replay_nondegenerate_and_pool_conservation` proves that both proofs are non-empty (`65,372` bytes), both spends have nonzero change (`363` and `76`), the nullifiers and salts across `[A, R, C1, C2]` are pairwise distinct, and `distinctClaim` pairs deposit `A` (`.deposit 0 0 0`) with transfer change `C1` (`.spendChange 0`) satisfying distinct origins, distinct salts, distinct nullifier inputs, `¬ NullifierHashCR_24`, and distinct input opening digests (proved).

Four scope limits distinguish `ReplayInstance.lean` from a complete non-degenerate `joint96` instance:

- `Dialogue.lean`, `Example.lean`, `Settled.lean`, and `Linked.lean` have zero diff against commit `0135d839706`, so the original [JointRefProbe.lean](jointref/JointRefProbe.lean) compiles unchanged with exit `0` and `6/6` standard-axiom theorems (measured). The degeneracy probes pass on `Example` and `Settled` because those files were left unmodified; the corresponding degeneracy predicates fail only on `ReplayInstance.lean`.
- `ReplayInstance.extract : Fin 2 → Option SpendEntry` (`ReplayInstance.lean:388–390`) is a hardcoded two-branch lookup returning `some transferEntry` and `some withdrawalEntry`. It does not read the proof bytes, the offer, or the oracle trace, and `ReplayInstance.lean` does not prove that `V2.Campaign.Pin3.accepts` extracts those witnesses from the proofs.
- `ReplayInstance.lean` is a standalone PIN-4 bundle. It constructs no `Game`, `Menu`, `Batch`, `Pool`, `HistoryB3`, `SpendsB3`, or `Settlement` instance and does not invoke `joint` or `joint96`.
- `ReplayInstance.ledger_conserved` checks `conserved` as defined in `Bound.lean`, summing spend inputs (`1,000 + 363 = 1,363`) against spend outputs plus change plus fees (`(600 + 363 + 37) + (250 + 76 + 37) = 1,363`). That equation double-counts intermediate change note `C1` (`363`) on both sides. True pool-wide conservation is `1,000 = 600 + 250 + 76 + 37 + 37`, proved in `probe2_replay_nondegenerate_and_pool_conservation`.

## 3. Audit of `satisfiable96`, `jointCol`, and `openCol`

[Witness96.lean](joint/Witness96.lean) genuinely inhabits the exact type signatures of `joint96` (for every `level : ℕ`) and `joint96_ideal` at `n = h = m = 2^20`, `Q = 2^96`, `k = 2^40`, `u = D1Route.Concrete.auxiliary = 68,172,904,398,848`, and `r = 1`, modulo the two explicit premises `hnoJointCol` and `hnoOpenCol`. The campaign lemmas (`payAll_support`, `payAll_sim`, `mkShape`, `mkMeter`, `mkReplay`, `mkReg`, `mkComplete`, `uniform_proj_mass`, `charge_replicate_outside`, `fullLogOf_costs`) are proved parametrically in symbolic `n`, `k`, `q`, and `u` without kernel-reducing `2^20`, `2^40`, or `2^96`.

As stated in [JOINT2.md](JOINT2.md) and confirmed by `probe2_witness96_vacuous_flags` (proved), the witness establishes logical consistency rather than cryptographic hardness or model-to-code refinement: `mkGame.accept := fun _ _ => False`, `mkPool.slots := []`, `mkBatch.extract := none`, `mkReport` is a self-pair, `mkMenu` reuses zero-change `Build.wTraceLog` (rejected by `Build.passesChange`), `mkMeter.runs` emits a one-entry trace, `mkNfRun` and `mkOpenRun` are bespoke costed predicates supplied with a constant `fullLogOf Q0 U0` receipt, `mkSaltRun` excludes collisions pointwise, and `routeModel96` uses `emptyReader` with empty log and `guess := none`.

Evaluating the two isolated collision premises produces one confirmation and one correction:

- `jointCol` asks for two distinct keys `z.1 j₁ ≠ z.1 j₂` among `n = 2^20` wallet keys sharing both `owner` and `nf` at fixed `Build.inputSalt`. Because `owner` and `nf` each output 10 M31 limbs, the ideal-model union bound is `C(2^20, 2) / p^20 = 1.263490873042304e-175 ≈ 2^-581.000001` (calculated), matching [JOINT2.md](JOINT2.md).
- `openCol` is genuinely a `Classical.choose` artifact, and `b3model/Bridge.lean:60` (`entriesOfAir`) should be refactored. Because `entriesOfAir` states only `∃ E : SpendsB3 g R, BoundEntries g R E` and `b3model/Model.lean:50` defines `recovered` via `.choose`, the fallback branch where `mkGame.accept` is `False` is erased. `probe2_entriesOfAir_unconstrained_fallback` (proved) confirms that any arbitrary `alt : SpendEntryB3` satisfies `BoundEntries` on unaccepted indices, so `openCol` cannot be reduced to `mkUnused` from the signature of `entriesOfAir` alone. Refactoring `entriesOfAir` to expose `∀ z i, ¬ (R.ok z.1 z.2 ∧ g.accept ...) → E.extractB3 z i = defaultEntry` (or defining `recovered` constructively) eliminates the unconstrained `Classical.choose` witness.
- [JOINT2.md](JOINT2.md) line 39 misstates the ideal-model rate of `openCol` when `E` returns the fixed fallback `mkUnused` as `≈ 2^-155`. `Opening.digest` ([redirect3/Consumption.lean](redirect3/Consumption.lean)) returns a 10-limb M31 digest (`Fin 10 → M`) of codomain size `p^10 ≈ 2^309.999999993`. For a fixed `mkUnused`, a single random `j = 0` deposit opening hits that digest with ideal probability `1 / p^10 = 4.794036609528784e-94 ≈ 2^-310` (and a union bound over `n = 2^20` keys gives `2^20 / p^10 = 5.026911731873254e-88 ≈ 2^-290`, calculated). The exponent `155` corresponds to the birthday scale `p^5`, not the second-preimage scale `p^10`.

## 4. Clean capped recompile and `#print axioms` audit

Every local SHA-256 digest in `docs/v2-128/joint/*.lean` matched [joint/sources.sha256](joint/sources.sha256) (measured). A scan of `docs/v2-128/joint/` found zero occurrences of `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, or `partial` outside comments and the `admitted` identifier in `Linked.lean`.

In a new sibling workspace on `BUILD_HOST` containing a symlink only to the untouched upstream `.olean` library (`upstream-lib`) and zero pre-existing `joint/*.olean` objects, I compiled all 18 `joint` modules plus both referee probes sequentially with Lean `4.36.0-rc2` (`b35cb10c`) via `lake env lean -j1 -M7000 -DElab.async=false` inside isolated `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroups (measured):

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Warnings | `#print axioms` |
|---|---:|---:|---:|---:|---:|---|
| `joint.Bound` | `0` | `2.11` | `4,945,020` | `0` | `0` | `2/2` standard |
| `joint.Campaign` | `0` | `2.17` | `4,931,928` | `0` | `0` | `4/4` standard |
| `joint.Limits` | `0` | `5.07` | `4,971,808` | `0` | `0` | `8/8` standard |
| `joint.Dialogue` | `0` | `1.92` | `4,926,244` | `0` | `0` | `4/4` standard |
| `joint.Example` | `0` | `2.35` | `4,936,028` | `0` | `0` | `5/5` standard |
| `joint.Settled` | `0` | `2.10` | `4,933,920` | `0` | `0` | `3/3` standard |
| `joint.Linked` | `0` | `1.73` | `5,008,384` | `0` | `0` | `2/2` standard |
| `joint.ReplayStep1` | `0` | `53.01` | `5,161,060` | `0` | `0` | `3/3` standard |
| `joint.ReplayStep2` | `0` | `18.10` | `5,113,368` | `0` | `0` | `5/5` standard |
| `joint.ReplayStep3` | `0` | `12.03` | `5,105,968` | `0` | `0` | `3/3` standard |
| `joint.ReplayEmpty0` | `0` | `22.42` | `5,115,080` | `0` | `0` | transitive via `ReplayInstance` |
| `joint.ReplayEmpty1` | `0` | `30.07` | `5,127,692` | `0` | `0` | transitive via `ReplayInstance` |
| `joint.ReplayPathA0` | `0` | `22.52` | `5,127,288` | `0` | `0` | transitive via `ReplayInstance` |
| `joint.ReplayPathA1` | `0` | `38.34` | `5,149,708` | `0` | `0` | transitive via `ReplayInstance` |
| `joint.ReplayPathC0` | `0` | `22.48` | `5,130,044` | `0` | `0` | transitive via `ReplayInstance` |
| `joint.ReplayPathC1` | `0` | `37.64` | `5,161,100` | `0` | `0` | transitive via `ReplayInstance` |
| `joint.ReplayInstance` | `0` | `3.40` | `5,079,576` | `0` | `0` | `11/11` standard |
| `joint.Witness96` | `0` | `4.63` | `4,989,612` | `0` | `0` | `2/2` standard |
| **Subtotal (18 `joint`)** | **`0`** | **`282.09`** | **`5,161,100`** | **`0`** | **`0`** | **`52/52` standard** |
| `jointref.JointRefProbe` | `0` | `2.80` | `5,037,908` | `0` | `0` | `6/6` standard |
| `jointref.JointRefProbe2` | `0` | `2.07` | `5,034,672` | `0` | `0` | `6/6` standard |

All `64/64` `#print axioms` declarations across the 20 logs depend exclusively on `[propext, Classical.choice, Quot.sound]`, with zero warnings and zero swaps. (My initial compilation of `JointRefProbe2.lean` failed on an extra lambda binder in `probe2_entriesOfAir_unconstrained_fallback`; removing that unused binder yielded exit `0`.)

## 5. Remaining obligations

Before claiming more than 128 bits of classical security without grinding within 1,300,000 CU for verification and settlement in one Solana transaction:

1. Correct the three prose errors in [JOINT2.md](JOINT2.md): relabel `9.8220933000226538e-40` as `coupling` (with `D = 6.2090038396499813e-40`, `-log2 D = 130.242761972`), note that `recovery` already includes `D` and excludes `key`, and correct the fixed-`mkUnused` ideal second-preimage rate for `Opening.digest` from `2^-155` to `1/p^10 ≈ 2^-310` (or `2^20/p^10 ≈ 2^-290` across all keys).
2. Refactor `b3model/Bridge.lean`'s `entriesOfAir` so unused branches return `defaultEntry` directly (removing the unconstrained `Classical.choose` artifact behind `openCol`), and decide whether `Example.lean` and `Settled.lean` should be moved off the superseded quadratic `design` curve or explicitly retired.
3. Close the SHA-256 `2^128` generic birthday limit and justify the cryptographic collision assumptions for fixed Plonky3 `0.6.1` Poseidon2-24 (`jointCol`, the fixed-fallback opening second-preimage term, and the five search terms in `joint96`, noting `price 128` sits at `125.672142008` work-normalised bits while `price 155` sits at `133.601646992`).
4. Build a non-degenerate B3 (PIN-5) instance with `V2Model.B3.Batch`, nonzero-change `Build.passesChange` traces, a proof-reading extractor rather than a constant `Fin 2` lookup, and pool-wide value conservation (`deposits = outputs + unspent change + fees`).
5. Prove model-to-code refinement against the pinned Aeneas translations (`AspisV2/Funs.lean` `ece31aa1`, `AspisV2Prover/Funs.lean` `24c8e54d`, `AspisV2Pool/Funs.lean` `d9243c1d`), SBF compilation, and single-transaction settlement within `1,300,000` CU after proof staging.

## Where this comes from

This report audits branch `v2-128-jointfix` at commit `36c07ce973c` from referee branch `v2-128-jointfixref`. The audited specification is [docs/v2-128/JOINT2.md](JOINT2.md), with Lean sources in [docs/v2-128/joint/](joint/), exact figures in [docs/v2-128/joint/figures.tsv](joint/figures.tsv), the original probe in [docs/v2-128/jointref/JointRefProbe.lean](jointref/JointRefProbe.lean), and the new adversarial probe in [docs/v2-128/jointref/JointRefProbe2.lean](jointref/JointRefProbe2.lean). No Rust source, overlay, pin manifest, or file outside `docs/v2-128` was modified, and no CU measurement was run.
