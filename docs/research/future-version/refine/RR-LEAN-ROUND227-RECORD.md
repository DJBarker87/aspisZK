Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through `RR_end_collision_partition` as applied to the round 196 `genN`.
Terminal-arm target: for ONE submitted forgery after `n` observed payments the bound is proved as a model theorem (`RR_end_N_comp_G_ev`, round 224). For a campaign of `k` submitted proofs it is NOT established. Round 227 reconciles the two per-submission figures (item 1, delivered), proves the combinatorial core of the corrected decoder lemma and its instance on `genNK` (item 2, in part), and does not prove a `genNK` bound (item 3, table only). Status: target not yet established.

# Round 227

Two new modules, `AspisRR227Figures.lean` and `AspisRR227Charge.lean`; one object emission of round 226's unchanged `AspisRR226Passes.lean` so that it can be imported. No earlier file is edited; no premise or theorem of an earlier round is changed. `origin/future-version` was merged; the merge touched none of the modules imported here.

## Where the round stopped

Item 1 is delivered. Item 2 is delivered in part: the first-read charging lemma (a start first read by pass `j` is charged at pass `j` and at no later pass), its sum-over-passes form, and its instance on the repeated-submission campaign of round 226. NOT delivered: the origin-weighted FreshKS score on the `genNK` log, the entry classification (`genN_entry_class`) for `genNK`, the first-read argument (`first_read_paid_or_reused`, `proverFirstPaid_prodNM`) for `genNK`, and the mass of `Ev` over a `genNK` log. Item 3 is a table of sizes only; no bound for `genNK` is proved.

## Item 1: which theorem gives which number

* About 25.9 units of `2^-100` per submission is PROVED, for the present node address `0x12 || l || r`, by RR-KS rounds 5 and 7: `campaign_attacker_count2` (`AspisRRKS5Campaign.lean:57`), `pass_expected_pathwise` (`AspisRRKS7Campaign.lean:126`, `PassExpected (verifierCharge40 + 909 * capMax)`), `passPath_le` (`AspisRRKS7Numeric.lean:110`) and `campaign_D4_pathwise` (`:117`). The per-pass charge `verifierCharge40 + 909 * capMax` lies in `[25.8, 25.9]` units (`proved_pass_window`, `AspisRR227Figures.lean`). It charges every one of up to 909 node reads of a pass at `capMax`. At `t = Q + k` it yields `(Q + k)/2^100` only in the regime `(25.9 - 0.999) k + 0.1 <= 0.97 Q`, and `bound5_exceeds_work` shows the expression exceeds `(Q + k)/2^100` for `Q < 24 k`.
* About 2.6 to 2.7 units is NOT a theorem about the verifier. It is `passTarget` (`AspisRRKS7Numeric.lean:126`), which the file itself marks "ARITHMETIC ONLY": at most 66 node reads per pass priced as cached (`capMax` each) and the other 909 priced as fresh in expectation (`(23/1024 + 1/256) capMax`). Its window is `[2.6, 2.7]` units (`passTarget_ge`, `passTarget_le`; restated as `target_window`). The pass-level bound at `passTarget`, `PassExpected passTarget`, is not proved: round 7 proved the expectation per fresh read and noted that a cached digest cannot be charged to the attacker; round 8 (`verifyMerged_shape`, `blocks_typeA_total`) counted the cached reads under a hypothesis `NCall` and found, by hand arithmetic that is not compiled, no table-independent bound below about 2.56 units. `passTarget_regime` and `campRhs7_exceeds` are conditional arithmetic about the value `passTarget`, not statements about the verifier.
* The statement "a submitted proof is worth about 2.6 attacker queries" in the RR-KS summary was therefore misreported: it presented an arithmetic target as the per-submission charge. The proved per-submission charge in the RR-KS accounting is about 25.9, more than nine times larger (`pass_ratio`). The change concerns reporting, not the protocol or the proofs.
* Neither is the per-submission charge on round 224's route `ev`. There the decodable node reads of the whole log are excluded by the event `Ev`, whose mass is `shiftEps (Q + 1111) = (Q + 1111) * 257 * (Q + 1111) / 2^256` (`AspisRR216Ks.lean:44`), below `2^-127` at every log length up to `2^60` (`shiftEps_small`), that is below `2^-27` units; the pass charge on that route is `verifierCharge40`, at most `0.151` units, plus a term that does not grow with `k` per pass but with the square of the log length. That statement is proved for ONE submission (`RR_end_N_comp_G_ev`). Whether the same exclusion carries over to `k` passes depends on the entry classification and the first-read argument for `genNK`, which are the undelivered part of item 2. Until then the only proved per-submission figures for the present format at `k >= 2` are 25.9 (RR-KS, present address) and, on the item-29 node format under `NodeSep`, 0.152 (`campaign_sep_bound`, `AspisRRKS9Campaign.lean:201`).

Hypotheses of the item 1 theorems: none beyond their arguments.

## Item 2 (part): the corrected decoder lemma (`AspisRR227Charge.lean`)

Definitions: `fscore addr w seen L` (a log entry is charged `w e` when its address is not in `seen`, then enters `seen`), `fcount addr a seen L` (how often address `a` is charged), `campCharge w (log, origins)` (the charge of a run's log with origins zipped on, addresses the log addresses).

* `fscore_append`: `fscore s (L1 ++ L2) = fscore s L1 + fscore (L1.reverse.map addr ++ s) L2`.
* `fscore_zero_of_seen`, `fscore_append_seen`: a part whose addresses all occur earlier is charged nothing.
* `fcount_le_one`: for every address, log and seen set, the address is charged at most once. With `fscore_append` this is the corrected lemma in score form: a start first read by pass `j` is charged at pass `j` and never again at a pass `i > j`.
* `fscore_anti`, `fscore_nonneg`: for a nonnegative charge, more seen addresses never raise the charge.
* `fscore_join_le`: for a log made of segments (one per pass), the charge is at most the sum of the segments' own charges, each with nothing seen before it, whatever was seen before the campaign.
* `twice_charge`: on `Round226.twice inp` (the same input submitted twice, nothing else), for every tape, decoder, input, oracle and nonnegative or arbitrary charge `w`, the charge of the `genNK` log with its origins equals the charge of one verifier pass `(L, replicate L.length verifier)`. This is the compiled correction of the counterexample of round 226: the second pass is charged nothing.

What this establishes: a model theorem about first-occurrence charging of an arbitrary log under an arbitrary charge function, and one instance on `genNK`. What it does not: it is not the origin-weighted FreshKS score of `genNK`; it does not say that FreshKS of a `genNK` run is bounded by `fscore`; it does not classify the entries of a `genNK` log; it does not bound the decodable reads of any pass. Those need `freshKS_pointwise_G`, `genN_entry_class`, `first_read_paid_or_reused` and `proverFirstPaid_prodNM` (rounds 223, 224) ported from `genN` to `genNK`, which needs a single-pass view of the `k`-submission run in place of `gen_run_view_N`; not started.

Hypotheses: `fscore_anti`, `fscore_nonneg` and `fscore_join_le` take `hw : forall e, 0 <= w e` (the charge is nonnegative); `twice_charge` takes none. Everything is generic in the address type with decidable equality.

## Item 3: sizes, units of `2^-100`

No bound for `genNK` is proved, so no size of a `genNK` bound exists. The figures below are the constants of the proved bounds of other experiments, labelled as such (exact rational arithmetic, as in round 226; not Lean theorems). Contract figure `Q_H + k`.

| `(n, k, Q_H)` | `Q_H + k` | RR-KS `campaign_sep_bound`, `0.03 Q + 0.152 k + 0.1`, item-29 format under `NodeSep`, the KS campaign, not `genNK` | RR-KS present format, `0.0283 Q + 25.9 k`, the KS campaign, not `genNK` |
|---|---|---|---|
| `(1, 1, 0)` | 1 | 0.252 | 25.9 |
| `(1000, 1, 0)` | 1 | 0.252 | 25.9 |
| `(1000, 2^20, 0)` | 1,048,576 | 1.594e5 | 2.715e7 |
| `(1000, 2^20, 2^40)` | 1.0995e12 | 3.299e10 | 3.117e10 |

The two small rows coincide because the KS campaign bound does not depend on `n`. The `genNK` figures for the `sep` route and for the `ev` route are not established: the sep-route bound for `genNK` needs the undelivered part of item 2 with `N = True`, `mu = 0`, and the ev-route bound needs the mass of `Ev` over a log of `Q + 1111 k` reads. The route `ev` was not reached.

`t` is not redefined: the adversary's hash invocations plus one per submitted proof.

## Obligations after round 227

1. to 8. as after round 186.
9. one submission: `RR_end_N_comp_G_ev` (model); campaign model `genNK` (round 226); first-read charging lemma and the repeated-submission instance (round 227, `fcount_le_one`, `fscore_join_le`, `twice_charge`); campaign bound open: the origin-weighted FreshKS score and the entry classification for `genNK`, the first-read argument for `genNK`, the mass of `Ev` over a `genNK` log. The per-submission figure of the present format is 25.9 in the RR-KS accounting (proved) and is not established on route `ev` for `k >= 2`.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 224 for one submission; for `k` submissions open (same as 9).
14. as after round 191.
15. as after round 196.

## Receipts

`RR-LEAN-ROUND227-RECEIPTS.json`; search path `RR-LEAN-ROUND227-LEAN-PATH.txt`. Compiles `AspisRR227Figures.lean` (`rr-r227-Figures-a1`) and `AspisRR227Charge.lean` (`rr-r227-Charge-a2`), and one object emission of the unchanged `AspisRR226Passes.lean` (`rr-r227-Passes-emit1`): exit 0, swap 0, cgroup MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, peak RSS about 4.8 GiB, wall time between 3 and 5 seconds; `#print axioms` of every theorem is `[propext, Classical.choice, Quot.sound]` or a subset. No `sorry`, no axiom, no `set_option` other than `autoImplicit false`. Raised limits: none. Development attempt not cited: `rr-r227-Charge-a1` (a missing namespace prefix and one rewrite that left a goal; no memory kill). Reused: every import outside this round.

## Hypotheses

* `fscore_anti`, `fscore_nonneg`, `fscore_join_le`: nonnegative charge. All other theorems of the round: none.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
