Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to `genN`.
Terminal-arm target: NOT established as a whole. Round 215's `RR_end_N_comp_Z` is restated as `RR_end_N_comp_E`, whose FreshKS term no longer charges the honest tree-node reads except through a shift-coincidence event; the term charged for that event is `2.0 * 10^-44` units of `2^-100` at `n = 1000, Q_H = 2^40`; the remaining per-payment charge is 34 honest chain reads at `capMax` each, about `0.963` units. The premises are those of `RR_end_N_comp_Z`. Status: target not yet established.

# Round 216

Eight new modules in `lean/refine/`: `AspisRR216Anchor.lean`, `AspisRR216Node.lean`, `AspisRR216Shift.lean`, `AspisRR216Mean.lean`, `AspisRR216Count.lean`, `AspisRR216Ks.lean`, `AspisRR216End.lean`, `AspisRR216Class.lean`. No earlier file is edited, no earlier premise or theorem is changed. `origin/future-version` was merged first (fast-forward to `b3128ed57a3`).

## Item 1: the decodable class of an honest node input and its probability

A node input is `nodeAddress left right = 0x12 ++ bytes left ++ bytes right` (65 bytes). Byte 32 is byte 31 of `left`, byte 33 is byte 0 of `right`, bytes 0 to 31 form the state `shiftS left` (`0x12` followed by the first 31 bytes of `left`; `stateOfBytes_nodeAddress`, `AspisRR216Node.lean:56`).

* `node_decodes_class` (`AspisRR216Node.lean:78`): if `decFinal (nodeAddress left right) T` decodes at some table `T`, then byte 31 of `left` is 0 and byte 0 of `right` lies in `161 .. 199`. Row 0 (label 160) is excluded because the initialisation row needs the first byte 85; labels `193 .. 199` reach the final rows 33 to 39. This is the class of RR-KS round 5's `node_class`, derived here from `decFinal_shape`.
* `nodeClass_mean` (`AspisRR216Class.lean:67`): for two independent uniform children the class has probability `1/256 * 39/256 = 39/65536`, about `2^-10.7` (`mean_coord`, `card_coord`). This is a statement about two free uniform states. In the run the children are oracle answers at addresses that depend on earlier answers; the run-level statement is the anchor below, not this probability.
* Decoding also needs a table cell. `decFinal_anchor` (`AspisRR216Anchor.lean:242`): if `e` does not begin with the byte 85 and `decFinal e T` decodes, then `T` holds a cell whose answer is `stateOfBytes e`. `dec` and the final-row decoder `fin` both select the public statement first (`dec_anch` `:189`, `fin_anch` `:210`); every branch of that selection starts from the endpoint state with `theUnique (advPre ..)`, `theUnique (absCells ..)`, `findCell` or `seek` (`seek_anch` `:62`, `ipw_anch` `:78`, `opw_anch` `:98`, `fps_anch` `:118`, `back_anch` `:151`) and returns `none` without a cell with that answer. The contrapositive is `decFinal_none_unanchored` (`:257`).
* `node_decodes_anchor` (`AspisRR216Node.lean:95`): a node input decodes at `T` only if some cell of `T` has the answer `shiftS left`.

Whether the class is inhabited at the decode level was not settled and no table was constructed. For the honest prover `left` is an oracle answer, so a decode needs a second cell whose answer equals `shiftS left` (item 2). A verifier-side node read whose sibling is chosen by the attacker can be arranged to meet the condition; that case is RR-KS round 6's and is not treated here.

## Item 2: the charge on the honest node reads

The event. `Ev tr` (`AspisRR216Shift.lean:203`): two entries of the trace have answers `w` and `v` with `w = shiftS v` (the two entries may coincide).

* `indexed_count_zero` (`AspisRR216Count.lean:190`): for an honest tree log, at any table whose cells all belong to a list `full` that contains the log, if `Ev full` fails then no read of the log is a decoded first read. A leaf read is rejected by `decFinal_none_leaf`; a node read decoded at `T` gives, by `node_decodes_anchor`, a cell `(b, shiftS left)` of `T`, hence an entry of `full`, and `left` is the answer of an entry of the same log (`indexedValue_mem`, `:175`); these two entries witness `Ev full`.
* `shift_density` (`AspisRR216Shift.lean:167`): at a fresh read whose table is covered by fewer than `Q` addresses, the answer lies in the shift-coincidence set (its own shift, the shift of an earlier answer, or the preimage of an earlier answer) with probability at most `257 * Q / 256^32`. `shift_mass` (`:189`): a program with at most `Q` first reads along every oracle has `hitsBad (shiftBad Q)` mass at most `Q * (257 * Q / 256^32)` (round 22's lemma A). `ev_hitsBad` (`:210`) and `Ev_mass` (`:239`): along a consistent trace with at most `Q` first reads `Ev` implies `hitsBad`, so `Ev` has mass at most `Q * (257 * Q / 256^32)`.
* `weighted_decoded_first_read_mean` (`AspisRR216Mean.lean:29`): the expectation form of `weighted_decoded_first_read_bound`. For every causal decoder, program and table, with the pathwise theorem's hypothesis `hbad` (each decoded start's bad mass is at most its charge), the lazy mean of "some decoded chain hits its bad set" is at most the lazy mean of the weighted count of fresh decoded starts. The proof is the pathwise proof with the budget `W - wt` replaced by the expected weight of the rest of the run.
* Counting. `joint_count` (`AspisRR216Count.lean:230`): for one honest call's simulator log, at any table whose cells lie in `full`, the decoded first reads number at most `34 + nu` when `Ev full -> 2^18 - 1 <= nu`. `blocks_count_E` (`:303`) carries this through the blocks of the `N`-call run and `prodN_starts_E` (`:367`): for every tape, campaign `C`, oracle `H` and `Q_H` with `AdvReads tape C H Q_H`,

  `decoderFirstReads decFinal emptyTable (eval H (prodN tape C)).1 <= Q_H + 34 n + (if Ev (eval H (prodN tape C)).1 then 262143 n else 0)`.

* Weights. `charged_weight40_E` (`AspisRR216Ks.lean:92`): pathwise, the weighted decoded-start count of the charged run is at most `Z * capMax + verifierCharge40 + M * capMax * [Ev of the charged trace]` when the decoded first reads of the prover's trace are at most `Z + [Ev] * M` on every oracle. `Ev_mass_charged` (`:149`): the mass of `Ev` on the charged run is at most `shiftEps (Q + 1111)`, `shiftEps Q' = Q' * (257 * Q' / 256^32)`. `restricted_union_bound_weighted40_E` (`:169`), `failure_union_collision_bound40P_model_E` (`:199`), `single_pass_KS_E` (`:243`): round 190's single-pass endpoint with `ksEpsE Q Z M = ksEpsZ Q Z + M * capMax * shiftEps (Q + 1111)`.
* Per-call charge, stated exactly. `mean_freshKS_N_E` (`:288`): for every `n`, `C : CampN n`, `D`, `Q_H` and `AdvBudgetN C Q_H`, the mean over injective tapes of the FreshKS score is at most `ksEpsE (traceLenN n + Q_H) (Q_H + 34 n) (262143 n)`, that is

  `kappa(n*786,507 + Q_H + 1111) + ((Q_H + 34 n) * capMax + verifierCharge40) + 2^-126 + 2^-454 + 262143 n * capMax * shiftEps(n*786,507 + Q_H + 1111)`.

  Per honest call: `34 * capMax` (the chain reads below) plus `262143 * capMax * shiftEps(..)` (the node reads, charged on `Ev`). Round 215 charged `262,218 * capMax` per call. `ksEpsE_zero` (`:54`): `ksEpsE Q Z 0 = ksEpsZ Q Z`.
* The route through the class probability alone would charge `262143 * 39/65536 * capMax`, that is `156.0 * capMax`, about `4.42` units per call; the anchor route does not need it.

## Item 3: the 73 chain and challenge reads, and the restated theorem

The simulator log of a call has 72 duplex-chain reads (`Round77.buildLog K x root payload 71`, indices 0 to 71) and one challenge read.

| reads | per call | `decFinal` | theorem |
|---|---|---|---|
| challenge read `bytes s ++ [1]` | 1 | `none` at every table | `challenge_dead` (`AspisRR216Node.lean:111`) |
| chain reads that are advance inputs `bytes s ++ [2]` | 38 | `none` at every table | `advance_dead` (`:102`), `producing_adv` (`AspisRR216Count.lean:56`) |
| chain reads that are absorb or initialisation frames: index 0 (initialisation frame), 1 (row-zero absorb), 3, 5, .., 53 (absorbs), 55 (reseed), 56, 58, .., 64 (absorbs) | 34 | counted | `chain_live_count` (`:47`), `build_filter` (`:106`) |

The 34 counted reads are honest transcript frames; the absorb frames chain to the previous advance cell and decode by design, so no rejection is claimed for them. The two reopened leaf reads and the sampler reads were rejected in round 215.

Restated theorems (`AspisRR216End.lean`): `RR_end_N_composed_E` (`:31`) and `RR_end_N_comp_E` (`:55`) are round 212's `RR_end_N_composed` and round 214's `RR_end_N_comp` with the first term `ksEps (traceLenN n + Q_H)` replaced by `ksEpsE (traceLenN n + Q_H) (Q_H + n * 34) (n * 262143)`. Premises as in round 215's `_Z` forms: `viewBudget`, `AdvBudgetN C Q_H`, and `RefBudget C D Q W` or `hcomp`. `ksEpsE_le_units` (`:77`) writes the term with explicit constants.

Sizes, in units of `2^-100` (exact rational evaluation by script of the definitions in the statements; `capMax` between `9061/(10^4 * 2^105)` and `9063/(10^4 * 2^105)`, `0.028316` to `0.028322` units; `verifierCharge40` between `0.150` and `0.15068` units; `Qv m = 786,507 n + Q_H`; compression budget `c = 0` at the first point, `c = 0` and `c = 2^40` at the second; values are not bit figures and no bit figure is claimed):

| term | `n = 1, Q_H = 0` | `n = 1000, Q_H = 2^40` |
|---|---|---|
| `(Q_H + 34 n) * capMax` | `0.9627` to `0.9629` | `3.1133 * 10^10` to `3.1140 * 10^10` |
| `verifierCharge40` | `0.150` to `0.15068` | `0.150` to `0.15068` |
| `2^-126 + 2^-454` | `1.49 * 10^-8` | `1.49 * 10^-8` |
| `262143 n * capMax * shiftEps(..)` | `1.02 * 10^-59` | `2.0 * 10^-44` |
| `kappa(n*786,507 + Q_H + 1111)` | `4.07 * 10^-35` | `7.95 * 10^-23` |
| inventory `(Q_H + 262,145 n + 1111) * C(264,22)/C(262144,22)` | `1.59 * 10^-31` | `6.63 * 10^-25` |
| `threeTermN n (64 QRef) QRef` | `4.33 * 10^-34` (`c = 0`) | `1.33 * 10^-30` (`c = 0`), `2.08 * 10^-25` (`c = 2^40`) |
| alias, duplicate and `Pal` terms, summed over the `n` calls | `8.28 * 10^-36` | `9.47 * 10^-27` |
| `collisionEps(QN n Q_H)` | `4.07 * 10^-35` | `7.95 * 10^-23` |
| `sum_m (Qv m + KK Qv m) / 2^256` | `2.26 * 10^-36` | `3.16 * 10^-27` |
| `C(n,2) / 2^256` | `0` | `5.5 * 10^-42` |
| total | `1.1127` to `1.1136` | `3.1133 * 10^10` to `3.1140 * 10^10` |

Round 215's `RR_end_N_comp_Z` at the same points: `7,425.0` to `7,426.7` at `n = 1, Q_H = 0`; `3.1141 * 10^10` to `3.1148 * 10^10` at `n = 1000, Q_H = 2^40`. At the second point the total is the attacker's own reads (`2^40 * 0.0283`) and the 34-read charge of the 1000 payments (`962.7` to `962.9` units) together; every other term is below `10^-22` units except `verifierCharge40`. The attacker-read slope is `0.028316` to `0.028322` units per read, unchanged. At `Q_H = 0` the bound grows by `0.9627` to `0.9629` units per observed payment.

## What this establishes and what it does not

Established (model level, relative to the premises listed): for the erased `N`-call run, the honest tree-node reads of the prover are decoded first reads only on the event `Ev` of two answers related by `shiftS`, and `Ev` has mass at most `Q * (257 * Q / 256^32)` on a run of at most `Q` first reads. The FreshKS term of the `N`-call bound is `ksEpsE`. No counterexample arose; no statement of the brief was found false.

Not established: the 34 honest chain reads per call remain charged `capMax` each; the real program; any bit figure; the realisation of root vectors and the other premises of `RR_end_N_comp` as in round 214. `nodeClass_mean` concerns two free uniform states and is not used by the endpoint. The class of `node_decodes_class` is a necessary condition; the argument does not use its inhabitedness. The sizes above are arithmetic on the displayed definitions and not a security claim.

## Where this stopped, and the next deliverable

All three items of the brief were delivered. Next deliverable: the 34 honest chain reads per call. They are the honest transcript's own starts (initialisation frame, row absorbs, reseed frame, Q22 absorbs); each is charged the classifier's per-start bound `capMax`. Either prove a smaller per-start bound for the honest transcript's frames (their bad event is a hit of the classifier on the honest transcript, not on an attacker-chosen frame), or identify them with the `verifierCharge40` ledger on the reads themselves; the per-payment charge `34 * capMax` is `0.9627` to `0.9629` units.

## Hypotheses

`decFinal_anchor`, `decFinal_none_unanchored`: first byte other than 85; the second also that `T` holds no cell with the answer. `node_decodes_class`, `node_decodes_anchor`: `decFinal (nodeAddress l r) T` decodes. `advance_dead`, `challenge_dead`, `producing_adv`: none. `weighted_decoded_first_read_mean`: `hbad`. `shift_density`: none (the table guard `Small T Q` is part of the bad set). `shift_mass`, `Ev_mass`: `hQ`, at most `Q` first reads along every oracle. `indexed_count_zero`: `not Ev full` and the table and log lying in `full`. `joint_count`, `blocks_count_E`: `Ev full -> 262143 <= nu`, `Good tape H bs k`, table and blocks in `full`. `prodN_starts_E`: `AdvReads tape C H Q_H`. `charged_weight40_E`: `hz`. `Ev_mass_charged`, `restricted_union_bound_weighted40_E`, `single_pass_KS_E`: `hq`, `hz`. `mean_freshKS_N_E`: `AdvBudgetN C Q_H`. `RR_end_N_composed_E`: `viewBudget`, `advBudget`, `RefBudget C D Q W`. `RR_end_N_comp_E`: `viewBudget`, `advBudget`, `hcomp`. `nodeClass_mean`: none. Nothing constrains what the adversary submits or queries; `AdvBudgetN` and `hcomp` are the read-count and compression-call budgets of rounds 203 and 214.

## Receipts

`RR-LEAN-ROUND216-RECEIPTS.json`; search path `RR-LEAN-ROUND216-LEAN-PATH.txt`. Cited attempts, each exit 0, swap 0, cgroup MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, peak RSS about 4.7 GiB (`AspisRR216Mean` 3.7 GiB): `rr-r216-Anchor-f2`, `rr-r216-Node-f1`, `rr-r216-Shift-f2`, `rr-r216-Mean-f1`, `rr-r216-Count-f1`, `rr-r216-Ks-f1` (emit), `rr-r216-End-a1` and `rr-r216-Class-a1` (check). `#print axioms` of every new theorem: `[propext, Classical.choice, Quot.sound]` or a subset of it. One declaration-scoped option, `set_option linter.constructorNameAsVariable false in` on `anch_of_advPre` (a linter, not a resource limit); no raised heartbeat or recursion limit. Development attempts (`rr-r216-Anchor-a1` to `a6` and `f1`, `rr-r216-Node-a1` to `a5`, `rr-r216-Shift-a1` to `a4` and `f1`, `rr-r216-Mean-a1`, `a2`, `rr-r216-Count-a1` to `a4`, `rr-r216-Ks-a1` to `a4`) are not cited; `Anchor-f1` and `Shift-f1` were superseded by `f2` after a comment edit. Reused, not recompiled: every import; the later modules were not recompiled after the comment-only change to `AspisRR216Anchor.lean` and `AspisRR216Shift.lean`.

## Obligation list after round 216

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls: `RR_end_N_comp_E`, relative to `viewBudget`, `AdvBudgetN` and `hcomp`; open: realisation of root vectors; the FreshKS term charges `capMax` on the 34 honest chain reads per call and on the adversary's reads, and the shift-coincidence term for the honest tree-node reads.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. FreshKS term for `N` calls: `mean_freshKS_N_E`; open: the 34 honest chain reads per call.
14. as after round 191.
15. as after round 196.
