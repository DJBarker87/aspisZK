Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the round 196 `genN`.
Terminal-arm target: the N-call terminal-arm bound is proved as a model theorem in its restated form, `RR_end_N_comp_G` (`AspisRR224End.lean:101`), under the premises of round 217's `RR_end_N_comp_F` plus route data that `RR_end_N_comp_G_ev` and `RR_end_N_comp_G_sep` discharge (the second one under the named assumption `NodeSepModel`, false for the present node address). The per-payment term `n * perCall` of round 217 no longer occurs. Not established: obligation 9's realisation of root vectors, any statement about the real program, any bit figure. Status: target not yet established.

# Round 224

Fourteen new modules and fifteen object emissions, all under `lean/refine/`. No earlier file is edited, no earlier premise or theorem is changed. `origin/future-version` was merged before compiling (fast-forward). The round-196 `genN` is used throughout.

## Where the round stopped

All four items are delivered, in order, each compiled on its own. Nothing was cut. The remaining obligations are listed at the end.

## Corrected forms (nothing was false; four statements needed a different form)

1. Round 223's honest-root conclusion `exists m h, m < n /\ h.replies.length = m /\ root = indexedValue (saltsN tape h) ...` quantifies over an arbitrary history `h`; the visit that owns the honest read is not named, and `indexedValue` depends on the table of `h` (`saltsN`). The table agreement of a visit's history cannot be recovered from it. Corrected form: `genN_entry_class_vis` and `honest_read_forged_binding_vis` name the visit `w` of the run (membership in the visit list, `w.call = callRecN ...`), and the drawn-root conclusion is about `w`.
2. `expE D (prodN tape C)` is not the run of `genN`: the recorded experiment of round 33 runs the verifier twice. Its log is the log of `genN` followed by one more copy of the verifier's log (`exp_prodN`). The transport is therefore a prefix relation plus a verifier-congruence, not an equality of runs.
3. `canon` and the enriched proof of the charged run change only message tags. The verifier, the chain samplers `chainR33` and the first cells read the proof through erased messages off row 33 only (`chain_erase_congr`, `verifier_erase_congr`).
4. `ProverFirstPaid`'s `Fresh` is a predicate on a run view `(log, ((statement, proof), bit))`, which does not carry the stored bytes, while `Reused` reads them. `FreshN` therefore quantifies over the oracles with the same single-pass view (`reused_transport` shows they have the same erased `genN` run).

## Item 1: the honest root and the forged root count under `Reused`

* `genN_visit_agree` (`AspisRR224Visits.lean:109`): every visit of `genN` has a history whose table agrees with the oracle. Proof by the invariant `VAgree` (as round 26's `Supported`).
* `visit_root_drawn` (`:119`): for a visit `w` with `w.call = callRecN tape H w.history m`, `m = w.history.replies.length`, `indexedValue (saltsN tape w.history) (baseN m) H 18 0` is among the roots of `Round47.drawn w.publicInput w.history w.call`, from `Round163.root_drawn`.
* `genN_entry_class_vis` (`AspisRR224Entry.lean:76`), `entry_owner_vis` (`:27`): round 223's classification with the owning visit named.
* `forged_root_committed` (`AspisRR224Forged.lean:19`): for an accepted verifier run with row-0 erased message `.initial root`, `parseSummed stored = some p` and `committedRoot p 0 = root`. Proof from `parsedS`, `TP_erased_rounds` and `OraclePortRootBytesC6.initial`.
* `honest_read_forged_binding_vis` (`AspisRR224Reused.lean:35`), `reused_of_drawn` (`:110`): an honest-origin read and a forged-row read of one decodable address give a visit whose drawn roots contain the forged first root, or `Coll`, or `DomainPrefixAnswer`; a drawn root equal to the forged first root makes `RootSplit.Reused (Round47.own (genN tape C D)) (eval H (erase (genN tape C D)))` true.
* `first_read_paid_or_reused` (`:134`): round 223's `first_read_paid_or_bound` with the second disjunct replaced by `Reused`. Premises are round 223's.

## Item 2: from the canonical input to the raw forgery

* `transcript_erase_congr` (`AspisRR224Canon.lean:57`), `chain_erase_congr` (`:81`), `verifier_erase_congr` (`:87`): two proofs with equal erased messages off row 33 give equal erased transcripts, equal chain samplers and the same verifier run.
* `verifier_canonInput` (`AspisRR224Exp.lean:22`), `exp_prodN` (`:29`): the log of `expE D (prodN tape C)` is `(run H (genN tape C D)).1` followed by `verLog` of the raw forgery; its acceptance bit is that of `genN`.
* `rows_log_erase_congr` (`AspisRR224First.lean:24`), `genN_log_rows` (`:38`), `charged_log_prefix` (`:55`): the charged run's log is the game's log followed by the log of the rows of the raw forgery, a prefix of the log of `genN`.
* `forgedFirst_prodN` (`:72`): round 219's `forgedFirst D (prodN tape C) H n` is the first cell of row `n` of the chain of the raw forgery.

## Item 3: `ProverFirstPaid`

* `FreshN tape C D N` (`AspisRR224Prover.lean:32`): for every oracle with the same single-pass view the proof is not `Reused`; the log has no `DomainPrefixAnswer` (round 221's mass); the log satisfies the route predicate `N`.
* `proverFirstPaid_prodNM` (`:40`): `ProverFirstPaid D (prodNM tape C) Q (FreshN tape C D N)` for every `tape`, `C`, `D`, every `Q` with `forall H, (eval H (prodN tape C)).1.length <= Q`, and every route `N` with `hN : forall L V, N (L ++ V) -> NodeInert L`. `ProverFirstPaid` is round 219's definition, unchanged. The proof applies `first_read_paid_or_reused` to the view of `genN` with `Q + 1111` as the first-read budget: acceptance by `exp_prodN`, `Coll` excluded by `hitsBad_of_prefix` from the premise `not binaryCollision (Q+1111)`, `DomainPrefixAnswer` and `NodeInert` from `FreshN`, the decodability and cell premises from `tableBefore_cells` and `charged_log_prefix`.
* Routes: `N = (fun L => not (Ev L))` with `NodeInert.of_notEv` for the present node address `0x12 || l || r`; `N = (fun _ => True)` with `NodeInert.of_sep` under `NodeSepModel`, the named assumption `NodeTagSeparated` for the model's node address (false for the present address; it concerns the item-29 format only).
* No proposition constrains what the adversary submits or queries; `hq` is the query-count budget.

## Item 4: `RR_end_N_comp_G`

* `badG` (`AspisRR224Union.lean:36`): `binaryCollision (Q+1111)`, or the paid-start hit `prefixHitAdv` of the recovered charged trace, or `DomainPrefixAnswer`, or the failure of `N`. `clean40G_at` (`:43`) and `union_at_G` (`:70`) are `clean40_at` and `AspisRefine.Collision.union_at` with `HitInPrefix40Adv` in place of `HitInPrefix40`.
* `reused_transport` (`AspisRR224Mass.lean:33`), `freshN_of` (`:59`), `hit_adv_prodNM` (`:70`), `freshKS_pointwise_G` (`AspisRR224Fresh.lean:29`): pointwise in `H`, the FreshKS score of the erased `genN` run is at most `indicator (badG ...) + 2^-126` on the single-pass experiment. A `Reused` run scores 0 (FreshKS requires `not Reused`); otherwise `freshKS_score_le_view`, `gen_run_view_N`, `single_failure_le`, `union_at_G`.
* `mass_coll`, `mass_pha`, `mass_dpa` (`AspisRR224Sum.lean:75`, `:50`, `:61`), `mass_badG` (`:87`): the mass of `badG` is at most `kappa (Q+1111) + (Q_H * capMax + verifierCharge40) + (Q+1111)/256^27 + mu`, with `Q = traceLenN n + Q_H` and `mu` the mass of the failure of `N`.
* `ksEpsG` (`:30`) is `ksEpsZ Q Z + (Q+1111)/256^27 + mu`; `freshKS_N_mean_G` (`:118`), `mean_freshKS_N_G` (`AspisRR224End.lean:39`).
* `RR_end_N_composed_G` (`:72`), `RR_end_N_comp_G` (`:101`): the conclusion of round 217's `RR_end_N_comp_F` with its first bracket `ksEpsE (traceLenN n + Q_H) Q_H (n * 262143) + n * perCall` replaced by `ksEpsG (traceLenN n + Q_H) Q_H mu`. Added premises: `N`, `hN`, `mu`, `0 <= mu`, and the bound `hmu` on the mass of `not N`.
* `RR_end_N_comp_G_ev` (`AspisRR224Routes.lean:60`): `N = not Ev`, `mu = shiftEps (traceLenN n + Q_H + 1111)`, with `mu_ev` (`:33`) from round 216's `Ev_mass`. Premises: exactly those of `RR_end_N_comp_F`.
* `RR_end_N_comp_G_sep` (`:82`): `N = True`, `mu = 0` (`mu_sep`, `:48`), additional premise `NodeSepModel`.
* `ksEpsG_le_units` (`:106`): `ksEpsG Q Z mu <= kappa (Q+1111) + (Z * 9063/320000 + 15068/100000 + 2^-26 + 2^-354 + (Q+1111) * 2^-116 + mu * 2^100) / 2^100`.

## Sizes (units of 2^-100)

Formal: the first bracket by `ksEpsG_le_units`. Arithmetic: the remaining terms of `RR_end_N_comp_G` evaluated in exact rational arithmetic from their definitions, with the stated assumptions (the compression budget `c = Q_H * 2049`, each adversary read at most 131072 bytes; the view budget `Qv j = Q + 1111`, a generous value; `capMax` and `verifierCharge40` at their proved tight bounds `9063/(10000 * 2^105)` and `15068/(100000 * 2^100)`). The arithmetic is not a Lean theorem.

| term | n = 1, Q_H = 0 | n = 1000, Q_H = 0 | n = 1000, Q_H = 2^40 |
|---|---|---|---|
| `kappa (Q+1111)` | 4.07e-35 | 4.06e-29 | 7.95e-23 |
| adversary reads `Q_H * capMax` | 0 | 0 | 3.11402e10 |
| `verifierCharge40` | 0.15068 | 0.15068 | 0.15068 |
| `2^-126` | 1.49e-8 | 1.49e-8 | 1.49e-8 |
| `2^-454` | 2.7e-107 | 2.7e-107 | 2.7e-107 |
| `DomainPrefixAnswer`, `(Q+1111)/256^27` | 9.48e-30 | 9.47e-27 | 1.32e-23 |
| `Ev`, `shiftEps (Q+1111)`, route `ev` (0 on route `sep`) | 1.75e-33 | 1.74e-27 | 3.41e-21 |
| honest chain reads (`n * perCall` in round 217) | 0 | 0 | 0 |
| reuse coverage | 1.59e-31 | 1.58e-28 | 6.63e-25 |
| `threeTermN` | 4.3e-34 | 1.3e-30 | 4.3e-22 |
| per-call sums | 8.3e-36 | 6.8e-30 | 9.5e-27 |
| `collisionEps (QN n Q_H)` | 4.07e-35 | 4.06e-29 | 7.95e-23 |
| `sum_m (Qv + KK * Qv)/2^256` | 2.3e-36 | 2.3e-30 | 3.2e-27 |
| `n choose 2 / 2^256` | 0 | 5.5e-42 | 5.5e-42 |
| total, route `ev` | 0.1506800149 | 0.1506800149 | 3.114023088e10 |
| total, route `sep` | 0.1506800149 | 0.1506800149 | 3.114023088e10 |

Terms proportional to honest or verifier reads: none is charged at `capMax`. The honest calls' chain reads are not charged at all; the verifier's reads are the fixed constant `verifierCharge40` of round 215 (per-row caps), independent of `n` and `Q_H`; the only term multiplying `capMax` is the adversary's own read count `Q_H`. Round 217's totals for comparison: 0.3143 at n = 1, Q_H = 0; about 163.8 at n = 1000, Q_H = 0; about 3.1140e10 at n = 1000, Q_H = 2^40. Sizes only; no bit figure is claimed.

## Hypotheses

* `genN_visit_agree`, `visit_root_drawn`: none beyond the visit's call record (`visit_root_drawn`) and table agreement.
* `forged_root_committed`: acceptance of the terminal verifier, `row 0 = .initial root`.
* `honest_read_forged_binding_vis`, `first_read_paid_or_reused`: round 223's: acceptance, `v.1` the `genN` log, the first-read budget `Q`, `NodeInert v.1`, a table whose cells lie in the log that decodes `a`, an honest-origin read of `a`, a forged-row read of `a`.
* `proverFirstPaid_prodNM`: `hq`, the route `N` with `hN`.
* `RR_end_N_comp_G_ev`: the premises of `RR_end_N_comp_F` and nothing else. `RR_end_N_comp_G_sep`: those and `NodeSepModel`.
* No `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`; the only `set_option` lines are `autoImplicit false`, the two `backward.isDefEq` switches (as in round 219) and `linter.constructorNameAsVariable false in` on `proverFirstPaid_prodNM` and `freshKS_pointwise_G` (the linter, not the elaboration of the declaration, exceeded the default heartbeats; the same switch as round 221's `domain_card`). No raised heartbeat, recursion or memory limit.

## What this establishes and what it does not

Model theorems about the round 196 `genN`, the single-pass prover `prodN` and round 33's experiment. Nothing about the real program or its refinement. The route `ev` is a theorem about the present node address; the route `sep` is about the item-29 format only and is conditional on `NodeSepModel`, which is false for the present address. `FreshN` and `badG` are events charged by their masses, not restrictions on what the adversary submits or queries.

## Receipts

`RR-LEAN-ROUND224-RECEIPTS.json`; search path `RR-LEAN-ROUND224-LEAN-PATH.txt`. Every cited compile: exit 0, swap 0, cgroup MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, peak RSS about 4.7 GiB, wall time between 2.1 and 4.0 seconds; `#print axioms` of every theorem is `[propext, Classical.choice, Quot.sound]` or a subset. Development attempts not cited: earlier numbered attempts of `Visits` (ambiguous `Origin`), `Reused` (a `rw` that did not apply; a namespace), `Exp` (unfolding of `gameN`), `First` (unfolding of `gameN`), `Prover` (a linter timeout), `Union` (missing object of round 221, then `exp` irreducible), `Mass` (a namespace), `Fresh` (`indicator` namespace, `gen_run_view_N` namespace), `Sum` (term-mode `indicator_or_le` timed out in `isDefEq`, replaced by the generic `ind_or4`), `End` (two opens); none with a memory kill. Reused: every import outside this round; object emissions of the unchanged sources of rounds 221 and 223 whose objects were absent.

## Obligation list after round 224

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls: `RR_end_N_comp_G` (routes `ev`, `sep`); the per-payment term is removed; open: realisation of root vectors.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. FreshKS term for `N` calls: closed as `mean_freshKS_N_G`: `ProverFirstPaid` proved for `prodNM`, the honest root and the forged root counted under `Reused`, the transport from the canonical input proved, the `DomainPrefixAnswer` and `Ev` masses in the freshness predicate. Open: the node-format route `sep` needs the item-29 format (the model's present node address does not satisfy `NodeSepModel`).
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
