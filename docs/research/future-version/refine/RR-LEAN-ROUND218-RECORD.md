Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to `genN`.
Terminal-arm target: NOT established. Round 217's `RR_end_N_comp_F` is unchanged and remains the strongest proved terminal-arm statement. This round proves the weighted first-read bound of a restricted prefix-hit event that charges only adversary-origin and verifier-origin starts, and reduces the restricted `HitInPrefix40` to one named statement, `HonestStartsInert` (item 2), which is not proved. Status: target not yet established.

# Round 218

Three new modules in `lean/refine/`: `AspisRR218Paid.lean`, `AspisRR218Adv.lean`, `AspisRR218Hit.lean`. No earlier file is edited, no earlier premise or theorem is changed. `origin/future-version` was already merged (no new commits).

## Item 1: the restricted prefix-hit event and its weighted bound (proved)

Marked trees. Round 24's `AspisRR.MarkedMass` has the marked query tree `Marked`, the paid-gated first-hit event `Hit` and the exact partition `hit_partition` of the library's `hitsChain3` into the paid and the complementary events. Its mass bound `paid_hit_mass` charges one common epsilon per paid query. `AspisRR218Paid.lean` adds the weighted form:

* `WBudget dec wt q t W` (`:40`): structural budget; a read consumes `wt i t` only if it is paid, fresh and the decoder starts a chain at it.
* `weighted_paid_hit_mass` (`:150`): if every decoded start's bad mass is at most `wt a T`, the mass of `Hit dec bad q t` is at most `W` whenever `WBudget dec wt q t W`.
* `pathW` (`:206`), `wbudget_of_pathW` (`:214`): the pathwise form (the marked analogue of `weightedReadsBound_of_traces`); `pwL` (`:260`), `pathW_eq_pwL`, `pwL_append`, `pwL_false`, `pwL_true`; `mbind`, `liftM`, `erase_mbind`, `erase_liftM`, `pathW_mbind`, `pathW_liftM_true`, `eval_erase_mbind`.

The event. `AspisRR218Adv.lean`:

* `isAdv` (`:44`): the paid origin is the adversary.
* `chargedM D Pm` (`:157`): the marked tree of the charged run: the prover `Pm`, then the verifier rows, every verifier read paid. `chargedM_trace` (`:162`): `erase (chargedM D Pm)` has exactly the trace of `ChargePrefix.charged D (erase Pm)`.
* `prefixHitAdv` (`:170`): `Hit decFinal (classifier40 decodePair) (chargedM D Pm) emptyTable tr`. Starts whose origin is an honest call (its sampler segment or its simulator segment) are unpaid; adversary and verifier starts are paid.
* `prefixHitHon` (`:176`): the same event for the complementary marks (honest-origin starts only).
* `prefixHit_partition` (`:182`): for every oracle, the round-33 event on the charged trace holds iff `prefixHitAdv` or `prefixHitHon` holds. This is pathwise, unconditional, and changes no premise.
* `prodNM` (`:115`), `erase_prodNM` (`:119`): the `N`-call prover of RR-KS 1 with the origin marks of `VisitTrace.game`; its erasure is `RoundKS1.prodN`.
* `pwL_blocks` (`:68`): over any block list, the paid weight is at most `advCount * capMax`; call blocks are unpaid and weigh exactly 0.
* `prodNM_pathW` (`:126`): given `AdvReads tape C H Q_H`, the paid weight of `prodNM` is at most `Q_H * capMax`.
* `chargedM_pathW` (`:209`): plus the verifier rows, `verifierCharge40`.
* `prefixHitAdv_mass` (`:195`) and `prefixHitAdv_mass_prodN` (`:226`): for every `N`-call campaign with `AdvReads` on every oracle, the mass of `prefixHitAdv` over `ChargePrefix.charged D (prodN tape C)` is at most `Q_H * capMax + verifierCharge40`.

What is charged: the adversary's own reads at `capMax` each, the verifier rows at `verifierCharge40`. Not charged: any honest chain read (round 217's `n * perCall`), any honest tree-node read (round 216's shift-coincidence term `n * 262143 * capMax * shiftEps`), the honest sampler reads. No `n`-dependent weight enters this bound.

`AspisRR218Hit.lean`:

* `HitInPrefix40Adv D Pm Q Fresh` (`:39`): round 33's `HitInPrefix40` with the added premise `Fresh` on the run (in the application: `Not Reused produced r`, the forged proof's three roots were not produced by an honest call) and the conclusion `prefixHitAdv` in place of `prefixHit`.
* `HonestStartsInert D Pm Q Fresh` (`:55`): on the same premises, `Not prefixHitHon` at the charged trace. This is the key lemma of item 2, stated; not proved.
* `hit_charged` (`:71`): round 33's `HitInPrefix40` (through `no_third_route`) gives a `hitsChain3` hit on the charged trace.
* `hitInPrefix40Adv_of_inert` (`:89`): `HonestStartsInert` implies `HitInPrefix40Adv`. This is a reduction of one statement to another, not a discharge: `HonestStartsInert` is the open obligation.

## Item 2: the key lemma (not proved; no counterexample)

Statement: `HonestStartsInert`. Not proved and not refuted.

What is proved towards it. The partition is exact, so the content of the lemma is that on an accepted, collision-free, fresh run the hit is not carried by a start whose first read lies in an honest call's sampler or simulator segment. Round 215 already shows the decoder never starts a chain at an honest sampler read, the challenge read, the advance reads or the leaf reads; the honest origins that can carry a decoded start are the 34 live chain reads and, on `Ev`, the tree-node reads of that call.

What remains, named. A hit start at address `a` is the first cell of a chain of the forged proof (`Decodes40`, `hit_implies_chain`); the decoded prefix at `a` is a function of `a`, the table before it and the trace after it (`bfollow g (traceFrom v.1 a) own pend T`). If `a` is also an honest live chain read, the same function gives the honest call's decoded prefix. The step to prove is: for each of the 34 live frames of the honest chain (`Round77.buildLog`), the decoded prefix carries the honest call's first root, so equality of the two addresses gives equality of the first roots, contradicting `Not Reused`; and for rows after the first, a frame equal to an honest frame forces equal duplex states, which are oracle answers, so by induction along the chain either the frames agree from the initialisation frame (equal roots) or two distinct addresses have equal answers (the collision event). This needs a faithful-decode statement for the honest simulator chain (the analogue of `Decodes40` for `Round77.buildLog K x c1 payload 71`), which the library does not contain. A second case is the honest tree-node read on `Ev`: its frame can parse as an absorb frame (`node_parse_witness`), so equality with a forged frame needs the state half to equal an honest child label, again an answer of the oracle at a different address (collision) or the same chain.

Where this stopped: after the statements and the reduction; the faithful-decode lemma for the honest chain frames is the next deliverable.

## Item 3: the FreshKS bound with only adversary and verifier starts charged

Not delivered as a theorem: it requires `HonestStartsInert`, and the restated `RR_end_N_comp_G` is not stated because its only new step would be that premise. What is proved is the mass of `prefixHitAdv` (item 1). If `HonestStartsInert` holds for `prodNM` with the run's freshness predicate, the FreshKS term of round 217's `mean_freshKS_N_F`, `ksEpsE (traceLenN n + Q_H) Q_H (n * 262143) + n * perCall`, would be replaced by `Q_H * capMax + verifierCharge40` plus the unchanged additive terms of `ksEpsE` (collision term at `traceLenN n + Q_H + 1111`, `2^-126 + 2^-454`), with the `n * perCall` and `n * 262143 * capMax * shiftEps` terms absent. The sizes below are arithmetic on the displayed definitions under that condition; they are not a theorem of this round.

Units of `2^-100` (`capMax` between `0.028316` and `0.028322`; `verifierCharge40` between `0.150` and `0.15068`; the other terms are round 217's table values at the same definitions):

| term | `n = 1, Q_H = 0` | `n = 1000, Q_H = 0` | `n = 1000, Q_H = 2^40` |
|---|---|---|---|
| `Q_H * capMax` | `0` | `0` | `3.1133 * 10^10` to `3.1140 * 10^10` |
| `n * perCall` (round 217) | absent | absent | absent |
| `verifierCharge40` | `0.150` to `0.15068` | `0.150` to `0.15068` | `0.150` to `0.15068` |
| `2^-126 + 2^-454` | `1.49 * 10^-8` | `1.49 * 10^-8` | `1.49 * 10^-8` |
| all other terms of round 217's table | at most `1 * 10^-30` | at most `8 * 10^-23` each | at most `8 * 10^-23` each |
| total (conditional) | `0.150` to `0.1507` | `0.150` to `0.1507` | `3.1133 * 10^10` to `3.1140 * 10^10` |

Per-payment residue, plainly. Under the condition above no term grows with the number of observed payments: the `0.1636` units per payment of round 217 is absent, and the constant `verifierCharge40` of about `0.15` units for the verifier's own reads remains. Without the condition (the present state) the proved bound is round 217's `RR_end_N_comp_F`, with about `0.1636` units per observed payment. No bit figure.

## What this establishes and what it does not

Established (model level): the weighted first-read union bound over paid starts of a marked tree; the exact pathwise partition of the round-33 charged-prefix event into the adversary-or-verifier-origin part and the honest-origin part; the mass of the adversary-or-verifier-origin part for the `N`-call prover, at most `Q_H * capMax + verifierCharge40`, from `AdvReads` only; the reduction of `HitInPrefix40Adv` to `HonestStartsInert`.

Not established: `HonestStartsInert` (item 2); any use of the restricted event in the FreshKS or `RR_end_N_comp` statement (item 3); the real program; any bit figure.

## Hypotheses

`weighted_paid_hit_mass`: `hbad` (each decoded start's bad mass is at most its weight; discharged for `decFinal`, `charge40` by `decFinal_le_charge40`), `WBudget`. `wbudget_of_pathW`: none beyond `Nonempty A`. `prodNM_pathW`, `prefixHitAdv_mass_prodN`: `AdvReads tape C H Q_H` on every oracle (the read-count budget of round 203; nothing constrains what the adversary submits or queries). `hit_charged`: `hq`, the length bound of the prover trace, as in round 33. `hitInPrefix40Adv_of_inert`: `hq` and `HonestStartsInert` (the open statement).

## Receipts

`RR-LEAN-ROUND218-RECEIPTS.json`; search path `RR-LEAN-ROUND218-LEAN-PATH.txt`. Cited attempts, each exit 0, swap 0, cgroup MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, peak RSS about 4.4 to 4.8 GiB, each a few seconds: `rr-r218-Paid-a1`, `rr-r218-Adv-a5`, `rr-r218-Hit-a5` (each emit). `#print axioms` of every new theorem: `[propext, Classical.choice, Quot.sound]` or a subset. No raised heartbeat, recursion or memory limit and no `set_option` in any new module. Development attempts not cited: `Adv-a1` to `a4` (`a3` failed on an unknown identifier and a goal-order error in the last theorem, fixed in `a4`; `a5` is the emit of the unchanged `a4` source), `Hit-a1` to `a4` (missing opens, then a `rfl` that timed out and was replaced by an unfolding). Reused, not recompiled: every import.

## Obligation list after round 218

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls: `RR_end_N_comp_F`; open: realisation of root vectors; the per-payment term is removed only if `HonestStartsInert` is proved.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. FreshKS term for `N` calls: `mean_freshKS_N_F`; the mass of the adversary-or-verifier-origin hit is bounded by `prefixHitAdv_mass_prodN`; open: `HonestStartsInert` (faithful decode of the honest chain's 34 live frames and the `Ev` node frames, then equality of first roots against `Not Reused`), then the restated FreshKS bound.
14. as after round 191.
15. as after round 196.
