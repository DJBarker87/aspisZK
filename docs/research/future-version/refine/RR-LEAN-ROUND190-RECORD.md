Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse` (through round 170's `RR_end_collision_partition`, as composed by round 188's `average_END_arbitrary` and round 189's `average_END_arbitrary_closed`). Terminal-arm target: proved for an arbitrary continuation in round 188 (`terminal_mass_bound`) and unchanged here. This round replaces the one retained term of that composition, the FreshKS mass, by an explicit expression.

# Round 190

## Answer to the match question

The existing knowledge-soundness endpoint does not match `mass(FreshKS)` on `gen coins post D` as stated. It differs in three places, each compiled below; all three are bridged, and FreshKS on `gen coins post D` is bounded by the model endpoint `AspisRefine.Collision.failure_union_collision_bound40P_model` at the trace-length budget `1573014 + Q_H`.

| Item | Endpoint (`rust_KS_at_transported_budget`) | FreshKS on `gen coins post D` | Compiled witness | Transport |
| --- | --- | --- | --- | --- |
| Event | Rust acceptance `RustAccepts c H (eval H P).2` and extractor failure | model acceptance `r.2.2 = true` and extractor failure | `rust_mass_can_vanish` (Audit:84): with a predicate that never accepts the Rust-side mass is 0 for every prover and oracle, so its left side bounds nothing about model acceptance without the converse refinement, which is not available | use the model theorem that the Rust endpoint is built on, which has no Rust premise (`single_pass_KS`) |
| Experiment and extractor view | `AspisR33.exp D P`: canonicalised proof, one verifier pass recorded, then a second verifier pass on the enriched input | single verifier pass on the raw forgery (`VisitTrace.experiment`) | `exp_log_strictly_longer` (Audit:60), `exp_view_not_same` (Audit:70): for every prover and oracle the two logs differ, the recorded log being longer, so `R16CanonExtractor.Same` never holds | `extract_exp_eq` (Extract:59): off the binary-collision event on an accepted recorded run, the two extractor results are equal for every coin tape; the collision event is already inside the endpoint's failure-or-collision event |
| Budget | `hq`: trace length of the whole prover at most `Q` for every oracle (the length of the honest prefix and the continuation, repeats included) | `budget` is on first reads; `count` bounds the continuation | none needed (`count` is already a premise of rounds 188 and 189) | `pairLog_length` (Match:26), `ksProver_length` (Match:43): trace length at most `(Q - 1112) + Q_H`, with `Q = 1574126` the fixture first-read constant, so `1573014 + Q_H` |

Not different, checked: the oracle law. Both sides are `lazyMean _ emptyTable`; the endpoint's average over total tables on the length domain is not used. The extractor, the decoder `D`, the decision `dV_aspisR33` and the coin space are the same objects. FreshKS is inside `KSFailure` (`freshKS_score_le_view`, Match:99), so a bound on the extraction-failure mass of the same view suffices.

## Established scope

Six new modules under `lean/refine/` (`AspisRR190Verifier`, `Extract`, `Single`, `Match`, `End`, `Audit`). No earlier file is edited; no premise or earlier theorem is changed.

Verifier (the R33 verifier depends on the proof only through erased messages).
- `derived33_erase` (:18), `rows_erase` (:24), `verifier_erase` (:62): `Decision.verifier D stored d pub pf' = Decision.verifier D stored d pub pf` whenever the proofs have equal erased messages.
- `hitmass_verifier_canon` (:70): `HitMass.verifier D d (canonInput i) = HitMass.verifier D d i`.

Extract (generic in the prover).
- `singleView` (:21): the single-pass run view `view (eval H (HitMass.original D dV_aspisR33 P))`.
- `original_canon33` (:25): the canonical prover changes only the proof field; log and acceptance are those of the raw prover.
- `exp_log` (:36): the log of `exp D P` is the single-pass log followed by one repeated verifier segment on the canonical input.
- `same_single_canon` (:45): the single-pass view and the canonical single-pass view satisfy `R16CanonExtractor.Same`.
- `extract_exp_eq` (:59): for `hq : forall H, (eval H P).1.length <= Q`, an accepted recorded run and not `binaryCollision (Q+1111)`, `extract (eval H (exp D P)) coins = extract (singleView D P H) coins`. Uses `CleanFacts.accepted_checks40`, `format_of_checks`, `format_of_enrich`, `wordsFromRun_eq_buildWords` and `CleanFacts.words_recorded`.

Single (generic in the prover).
- `ksEps` (:20) is the endpoint's right-hand side, `ksEps_eq` (Match) shows it equals `Stage2.RRKS.epsilonKS` by `rfl`.
- `single_failure_le` (:32): pointwise in the oracle, the single-pass extraction failure mass is at most `failureOrCollisionMass (Q+1111)` of the recorded run.
- `single_pass_KS` (:51): `lazyMean (HitMass.original D dV_aspisR33 P) emptyTable (fun run => failureMass (view run)) + QueryScanModelFailure.failureProbability (2^18) <= ksEps Q`, premise `hq` only.

Match (the campaign).
- `ksProver tape post := Round174.twoCallProgram tape post` (:22).
- `gen_run_view` (:71): `extractorView (eval H (erase (genFixed tape post D))) = singleView D (ksProver tape post) H`, using round 188's `actual` and the new `actual_ok` (:54), which supplies the acceptance bit of the run.
- `freshKS_le_single` (:134), generic in the trace: FreshKS mass at most the single-pass failure mass.
- `freshKS_mass_ks` (:149) and `freshKS_mass_ks_noscan` (:165): for every coin value and every continuation with `count`, `lazyMean (erase (gen coins post D)) emptyTable (coinScore (FreshKS (own (gen coins post D)))) <= ksEps ((Q - 1112) + Q_H)` (the first form carries the query-scan term on the left).

End.
- `average_END_explicit` (End:20) and `average_END_explicit_compression` (End:49):
  `mean (weakMass (erase (gen coins post D))) <= ksEps (1573014 + Q_H) + (Q_H + 524290 + 1111) * (C(264,22)/C(262144,22)) + threeTerm (64*(C_H + C_V)) Q + 6*Q^2/256^32`.
  Premises: `hash`, `count`, `budget`; the quantifier over `post` is universal. The compression form sets `Q_H = C_H`.
- `fixture_average_END_explicit` (Audit:95): the same bound for round 188's fixture continuation with `C_H = 9`, `Q_H = 1`, `Q = 1574126`, so the three premises are jointly satisfiable.

Before and after for the one term replaced: round 189's bound carried `mean (lazyMean (erase (gen coins post D)) emptyTable (coinScore (FreshKS ..)))`; it is now `ksEps (1573014 + Q_H)`. The carrier, the quantifiers over `coins` and `post` and the other terms are the same. The replaced term is an upper bound, so the inequality is weaker than the one with the exact mass; nothing is counted twice in the other direction: the endpoint's own collision term `kappa (Q'+1111)` and the END bound's `6*Q^2/256^32` bound different events and are both added, which is conservative.

Table of terms (extends round 189's):
| Term | Source | Charged by |
| --- | --- | --- |
| FreshKS | round 190 | `ksEps (1573014 + Q_H)`, with `Q_H` the continuation read count |
| key-schedule `(Q_H + Q_S + 1111) * C(264,22)/C(262144,22)` | round 170 | `Q_S = 524290` |
| terminal `threeTerm (64*(C_H + C_V)) Q` | rounds 180, 187, 188 | `chargedTerminal` |
| Collision `6*Q^2/256^32` | round 159 | `Collision iv Q`, once |
| Outside | round 189 | `0` |

## Remaining premises

- `hash`, `count`, `budget`: work budgets on the continuation's compression cost, read count and first reads. No premise constrains what `post` submits or queries beyond these budgets. `budget` (first reads, `Q`) and the trace-length budget of the endpoint (`1573014 + Q_H`) are different quantities: `Q` is a parameter proved only for the fixture; the endpoint's budget is derived from `count` and `pairLog_length`.
- Attachments to the real code, not discharged: the model verifier `AspisR33` and the decision `dV_aspisR33` are model objects; the link from the deployed Rust acceptance to the model acceptance (the direction `rust_refines_offCollision_oca_six`, off the collision event `Bad`) is a separate step that is not used here. The endpoint used here needs none of its contract hypotheses (`hsem` and the five library contracts), because it is the model theorem.
- The campaign shape of rounds 168 and 188 (exactly two honest calls, then a deterministic continuation).

## What is not claimed

- Out of scope: the real program; any bit figure. `ksEps` is not evaluated numerically here.
- The bound is on the model experiment `gen`. It does not state that the real prover's calls are the model's `callCode`, nor that the simulator-to-real step holds.
- `single_pass_KS` and `extract_exp_eq` are about the model recorded experiment of this lane; they are model theorems, not source refinements.
- Privacy, completeness and the wallet are not touched. Redirect resistance of observed proofs is not established.

## Hypotheses

`derived33_erase`, `rows_erase`, `verifier_erase`, `hitmass_verifier_canon`, `original_canon33`, `exp_log`, `same_single_canon`, `gen_run_view`, `pairLog_length`, `freshKS_le_single`: none beyond the objects named. `extract_exp_eq`, `single_failure_le`, `single_pass_KS`: `hq` (trace-length budget of the prover). `ksProver_length`, `freshKS_mass_ks`, `freshKS_mass_ks_noscan`: `count`. `average_END_explicit`: `hash`, `count`, `budget`.

## Validation and receipts

Entry revision `90e56e2775b`; `origin/future-version` already contained in the branch. Each module compiled as its last attempt in the X20 environment from the committed source (hashes in the receipts), `lean -j1 -M7000 -DElab.async=false`, dependency objects reused, one capped scope at a time (8 GiB max, 6 GiB high, no swap). Earlier exploratory attempts while writing were against changed sources and are not receipts; two exploratory forms of `gen_run_view` and `freshKS_score_le` stopped at kernel resource limits and were replaced by the generic-in-the-trace forms above, not rerun with larger limits. Receipts: `RR-LEAN-ROUND190-RECEIPTS.json`; path list `RR-LEAN-ROUND190-LEAN-PATH.txt`, sha256 `d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`. Only propext, Classical.choice and Quot.sound occur (`pairBudget_value` uses propext and Quot.sound only). Raised limits: none.

| Module | Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| `AspisRR190Verifier.lean` | `rr-r190-Verifier-f1` | 0 | 0:01.55 | 4502600 | 0 |
| `AspisRR190Extract.lean` | `rr-r190-Extract-f1` | 0 | 0:01.70 | 4509816 | 0 |
| `AspisRR190Single.lean` | `rr-r190-Single-f1` | 0 | 0:01.54 | 4618764 | 0 |
| `AspisRR190Match.lean` | `rr-r190-Match-f1` | 0 | 0:08.05 | 6358724 | 0 |
| `AspisRR190End.lean` | `rr-r190-End-f1` | 0 | 0:01.60 | 4633172 | 0 |
| `AspisRR190Audit.lean` | `rr-r190-Audit-f1` | 0 | 0:01.58 | 4619608 | 0 |

Out of scope: the real program; any bit figure.
Status: target not yet established.

landing check exits 0
