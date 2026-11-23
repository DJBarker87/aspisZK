Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to `genN`.
Terminal-arm target: NOT established as a whole. Round 216's `RR_end_N_comp_E` is restated as `RR_end_N_comp_F` (`AspisRR217End.lean:55`), whose FreshKS term no longer charges the adversary-rate `capMax` on the 34 honest chain reads per call: each honest call is charged its chain reads by the per-row caps, `perCall`, between `0.16363` and `0.16365` units of `2^-100`, down from `34 * capMax`, `0.9627` to `0.9629`. A per-payment residue remains. The premises are those of `RR_end_N_comp_E`. Status: target not yet established.

# Round 217

Five new modules in `lean/refine/`: `AspisRR217Chain.lean`, `AspisRR217Count.lean`, `AspisRR217Ks.lean`, `AspisRR217Num.lean`, `AspisRR217End.lean`. No earlier file is edited, no earlier premise or theorem is changed. `origin/future-version` was merged first (fast-forward to `3fc0b6e2913`).

## Item 1: route (b), a bad start inside an honest call's own transcript

Not proved. No counterexample arose either.

What the endpoint charges. `single_pass_KS_E` (round 216) bounds the extraction failure of the single-pass view by `binaryCollision` or `prefixHit (classifier40 ..) D P run`, and `prefixHit` is a union over every decoded first read of the prover trace followed by the verifier trace (`bad40`, `AspisR33FailureBound.lean`; the transcript-to-prefix step is the hypothesis `HitInPrefix40`, discharged in `AspisR33CleanJoin`). The union bound charges a decoded start at an honest chain read exactly as it charges one at an attacker read. `FreshKS` is `KSFailure r c ∧ ¬ Reused produced r` (`AspisRRRootSplit.lean:20`); `freshKS_le_single` passes from `FreshKS` to the full single-pass failure mass, and no step on that path uses `¬ Reused`.

Why (b) is not available at this interface. To remove the honest chain reads one needs a restricted event: that failure of the extractor on a proof none of whose three committed roots was produced by an honest call implies a classifier hit at a decoded start that is not one of that call's chain reads. That is a new proof of `HitInPrefix40` for a restricted `prefixHit`, about the extractor's decoded transcript, and it needs the identification of the decoded chain with the forgery's frames. The motivating observation (the initialisation frame carries the first committed root, `publicInit_eq`, so a forgery with a different first root reads different frames from the first read on) is an informal argument here; it is not compiled and is not used. The route (b) deliverable of this round is therefore: not established, with the missing obligation named (restricted `prefixHit` and its `HitInPrefix40`), and route (a) delivered.

## Item 2: route (a), per-row caps for the 34 honest chain reads

Per call, the chain log is `Round77.buildLog K x c1 Round87.payload 71` (indices 0 to 71). `chainCap n` (`AspisRR217Chain.lean:40`):

| index | frame | cap | theorem |
|---|---|---|---|
| 0 | initialisation frame | `classCap 0` | `charge40_rawInit` (`:92`) |
| 1 | row-zero absorb (`PublicInitFrame.row0`, an absorb of row 0) | `classCap 0` | `charge40_rawRowZero` (`:100`) |
| 3, 5, .., 53 | absorbs of rows 1 to 26 | `classCap row` | `charge40_rawAbsorb` (`:81`), `payload_len` (`:64`) |
| 55 | reseed frame | `capMax` | `charge40_le_capMax` |
| 56, 58, .., 64 | absorbs of rows 27 to 31 | `classCap row` | `charge40_rawAbsorb` |
| the other 38 below 72 | advance inputs | `0` | `advance_dead` |

`charge_le_chainCap` (`:117`): the charge of a live chain read is at most its cap. `entry_weight_le` (`:173`): the contribution of the read at index `n <= 71` to the weighted count is at most `chainCap n` (the advance reads contribute `0` because `decFinal` is `none`). `chain_weight` (`:188`) and `chain_weight_perCall` (`:213`): at every table, the weighted decoded-first-read count of the chain log is at most `perCall = sum_{n < 72} chainCap n`.

The payloads of the honest call are `Round87.payload`; `payload_len` shows rows 0 to 31 have length at most `3717 = D`, so each frame is an absorb frame of the selected parameters (`RawTranscriptFrameBytes.absorb_eq`); `charge40_rawInit` uses `x.initFits` of the public statement.

Size (`AspisRR217Num.lean`): `perCall_closed` (`:83`): `perCall = 1795201 * atom + 4 * openingCap + 2 * queryCap` (rows 0 twice, 1 to 25, 26, 27 to 30, 31, and the reseed frame at `capMax = queryCap`). `perCall_le_tight` (`:101`): `perCall <= 16365 / (10^5 * 2^100)`; `perCall_ge` (`:107`): `16363 / (10^5 * 2^100) <= perCall`. The sum over 72 indices is taken over abstract class caps first (`sum_v`, `chainCap_eq_v`), then the caps are evaluated.

Counting, with weights (`AspisRR217Count.lean`):

* `joint_weight` (`:48`): one honest call's simulator log has weight at most `perCall + nu * capMax` at any table whose cells lie in the full trace, where `Ev full -> 2^18 - 1 <= nu`. The tree-node reads are charged `capMax` each and only on `Ev` (round 216's `indexed_count_zero`); the challenge and leaf reads are rejected (round 215/216); the chain reads are charged `perCall`.
* `blocks_weight_E` (`:110`), `starts_weight_E` (`:166`), `prodN_weight_E` (`:183`): for `AdvReads tape C H Q_H`, the weight of `eval H (prodN tape C)` at the empty table is at most `Q_H * capMax + n * perCall + (if Ev then n * 262143 * capMax else 0)`. The sampler reads of an honest call weigh `0`.

Endpoint (`AspisRR217Ks.lean`): `charged_weight40_F` (`:56`), `restricted_union_bound_weighted40_F` (`:104`), `failure_union_collision_bound40P_model_F` (`:133`), `single_pass_KS_F` (`:176`): round 216's `_E` chain with a weight hypothesis on the prover trace in place of the count hypothesis. `freshKS_N_pointwise_F` (`:198`) and `mean_freshKS_N_F` (`:226`): mean FreshKS at most

`ksEpsE (traceLenN n + Q_H) Q_H (n * 262143) + n * perCall`,

that is `kappa(n*786,507 + Q_H + 1111) + (Q_H * capMax + verifierCharge40) + 2^-126 + 2^-454 + 262143 n * capMax * shiftEps(n*786,507 + Q_H + 1111) + n * perCall`.

## Item 3: the restated theorem and its size

`RR_end_N_composed_F` (`AspisRR217End.lean:31`) and `RR_end_N_comp_F` (`:55`) are round 212's `RR_end_N_composed` and round 214's `RR_end_N_comp` with the first term replaced by `ksEpsE (traceLenN n + Q_H) Q_H (n * 262143) + n * perCall`. Premises as in `RR_end_N_comp_E`: `viewBudget`, `AdvBudgetN C Q_H`, and `RefBudget C D Q W` or `hcomp`. `ksEpsF_le_units` (`:117`) writes the term with explicit constants.

Sizes, in units of `2^-100` (rational evaluation of the definitions in the statements; `capMax` between `9061/(10^4 * 2^105)` and `9063/(10^4 * 2^105)`, `0.028316` to `0.028322` units; `verifierCharge40` between `0.150` and `0.15068`; `perCall` between `0.16363` and `0.16365`; compression budget `c = 0`; values are not bit figures and no bit figure is claimed). The terms other than the first four rows are those of round 216's table at the same definitions; at `n = 1000, Q_H = 0` they are bounded above by their values at `n = 1000, Q_H = 2^40` (each term is nondecreasing in `Q_H`; not separately evaluated).

| term | `n = 1, Q_H = 0` | `n = 1000, Q_H = 0` | `n = 1000, Q_H = 2^40` |
|---|---|---|---|
| `Q_H * capMax` | `0` | `0` | `3.1133 * 10^10` to `3.1140 * 10^10` |
| `n * perCall` | `0.16363` to `0.16365` | `163.63` to `163.65` | `163.63` to `163.65` |
| `verifierCharge40` | `0.150` to `0.15068` | `0.150` to `0.15068` | `0.150` to `0.15068` |
| `2^-126 + 2^-454` | `1.49 * 10^-8` | `1.49 * 10^-8` | `1.49 * 10^-8` |
| `262143 n * capMax * shiftEps(..)` | `1.02 * 10^-59` | at most `2.0 * 10^-44` | `2.0 * 10^-44` |
| `kappa(n*786,507 + Q_H + 1111)` | `4.07 * 10^-35` | at most `7.95 * 10^-23` | `7.95 * 10^-23` |
| inventory `(Q_H + 262,145 n + 1111) * C(264,22)/C(262144,22)` | `1.59 * 10^-31` | at most `6.63 * 10^-25` | `6.63 * 10^-25` |
| `threeTermN n (64 QRef) QRef` | `4.33 * 10^-34` | at most `1.33 * 10^-30` | `1.33 * 10^-30` |
| alias, duplicate and `Pal` terms | `8.28 * 10^-36` | at most `9.47 * 10^-27` | `9.47 * 10^-27` |
| `collisionEps(QN n Q_H)` | `4.07 * 10^-35` | at most `7.95 * 10^-23` | `7.95 * 10^-23` |
| `sum_m (Qv m + KK Qv m) / 2^256` | `2.26 * 10^-36` | at most `3.16 * 10^-27` | `3.16 * 10^-27` |
| `C(n,2) / 2^256` | `0` | at most `5.5 * 10^-42` | `5.5 * 10^-42` |
| total | `0.3136` to `0.3143` | `163.78` to `163.80` | `3.1133 * 10^10` to `3.1140 * 10^10` |

For comparison, round 216's bound at the same points: `1.1127` to `1.1136`; about `963` at `n = 1000, Q_H = 0` (`34 n * capMax` plus `verifierCharge40`); `3.1133 * 10^10` to `3.1140 * 10^10`.

Per-payment residue, plainly. The bound is not of the form `(Q_H + k)/2^100` in the attacker's work alone. At `Q_H = 0` it grows by `0.16363` to `0.16365` units per observed payment (about `0.1636` units; round 216: `0.9627` to `0.9629`), plus the constant `verifierCharge40` of about `0.15` units for the verifier's own reads. The attacker-read slope is unchanged, `0.028316` to `0.028322` units per read. Observed payments are not attacker work under the contract, so the per-payment term is not removed by this round; the obligation that would remove it is route (b) of item 1.

## What this establishes and what it does not

Established (model level, relative to the premises listed): for the erased `N`-call run, the weighted count of decoded first reads of the prover trace is at most `Q_H * capMax + n * perCall` plus, on `Ev`, `n * 262143 * capMax`; the FreshKS term of the `N`-call bound is `ksEpsE (traceLenN n + Q_H) Q_H (n * 262143) + n * perCall`; the honest chain reads are charged their rows' caps, as the verifier's reads of the same frames are in `verifierCharge40`. No counterexample arose; no statement of the brief was found false.

Not established: removal of the per-payment charge (route (b)); the real program; any bit figure; the realisation of root vectors and the other premises of `RR_end_N_comp` as in round 214. The sizes above are arithmetic on the displayed definitions and not a security claim.

## Where this stopped, and the next deliverable

Item 1 (route (b)) not proved; item 2 (route (a)) delivered in full; item 3 delivered. Next deliverable for the per-payment term: a restricted `prefixHit` that excludes decoded starts belonging to the chain logs of honest calls, with a proof that extraction failure of a proof with no honest committed root hits only the remaining starts (a new `HitInPrefix40` for the restricted event), or a compiled counterexample to that statement.

## Hypotheses

`payload_len`: `row <= 31`. `charge40_rawAbsorb`: `row < 33`, `data.length <= 3717`. `charge_le_chainCap`, `entry_weight_le`: `n <= 71`. `chain_weight`: `N <= 71`. `joint_weight`, `blocks_weight_E`: `Ev full -> 262143 <= nu`, table and blocks in `full`, `Good tape H bs k`. `prodN_weight_E`: `AdvReads tape C H Q_H`. `charged_weight40_F`: `0 <= B` and the weight hypothesis on the prover trace. `restricted_union_bound_weighted40_F`, `failure_union_collision_bound40P_model_F`, `single_pass_KS_F`: `hq`, `hz`. `mean_freshKS_N_F`: `AdvBudgetN C Q_H`. `RR_end_N_composed_F`: `viewBudget`, `advBudget`, `RefBudget C D Q W`. `RR_end_N_comp_F`: `viewBudget`, `advBudget`, `hcomp`. Nothing constrains what the adversary submits or queries; `AdvBudgetN` and `hcomp` are the read-count and compression-call budgets of rounds 203 and 214.

## Receipts

`RR-LEAN-ROUND217-RECEIPTS.json`; search path `RR-LEAN-ROUND217-LEAN-PATH.txt`. Cited attempts, each exit 0, swap 0, cgroup MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, peak RSS about 4.7 to 4.8 GiB: `rr-r217-Chain-a3`, `rr-r217-Count-a2`, `rr-r217-Ks-a2`, `rr-r217-Num-a4`, `rr-r217-End-a2` (each emit). `#print axioms` of every new theorem: `[propext, Classical.choice, Quot.sound]` or a subset of it. No raised heartbeat, recursion or memory limit and no `set_option` in any new module. Development attempts not cited: `Chain-a1`, `a2`, `Count-a1`, `Ks-a1`, `Num-a1` to `a3`, `End-a1`. `Num-a1` failed on name resolution and a kernel memory error, and `Num-a2` (the same normalisation of the 72-term sum with the class caps unfolded) was killed by the Lean memory limit at about 7.2 GiB peak RSS; it was not rerun: the module was restructured so that the sum is taken over abstract class caps (`sum_v`) and only the six caps are evaluated (`Num-a4`, 5 s, 4.8 GiB). Reused, not recompiled: every import, including round 216's emitted modules.

## Obligation list after round 217

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls: `RR_end_N_comp_F`, relative to `viewBudget`, `AdvBudgetN` and `hcomp`; open: realisation of root vectors; the FreshKS term charges `capMax` on the adversary's reads, the per-row caps on the honest chain reads (`n * perCall`, about `0.1636` units per observed payment) and the shift-coincidence term for the honest tree-node reads.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. FreshKS term for `N` calls: `mean_freshKS_N_F`; open: the per-payment term `n * perCall` (route (b): restricted `prefixHit` and `HitInPrefix40`).
14. as after round 191.
15. as after round 196.
