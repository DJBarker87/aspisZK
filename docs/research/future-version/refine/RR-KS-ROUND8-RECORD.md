Proved: (1) the trace-level lemma for a verifier pass, compiled. Every node read of a merged slot consumes at least one digest, and each consumed digest is the answer of an earlier read of the same slot (a leaf read, or a node read of the previous level), each answer consumed at most once: `runLevel_level` (`AspisRRKS8Trace.lean:91`), `runLevels_chain` (:194), `hashLeaves_sub` (:218), `hashLeaves_length` (:257), `tailB_shape` (:275), `verifyMerged_shape` (:297). The only other child of a node read is a sibling taken from the proof bytes. (1') The count of the reads that can consume only already-cached digests, as a combinatorial statement about those traces: `level_count`, `chain_count`, `verifyMerged_typeA`, `verifyMergedAll_typeA`, `dV_typeA`, `pass_typeA`, `blocks_typeA_total` (`AspisRRKS8Count.lean:52` to `:195`): for any predicate `C` on reads, the reads that are not `C`-reads and consume only answers of `C`-reads number at most `22` per merged slot and at most `66` per pass, PROVIDED a `C`-read consumes only answers of `C`-reads (`NCall`, an explicit hypothesis). Not proved (stays open): (2) `PassExpected P` for any `P` below `verifierCharge40 + 909 * capMax` (round 7's `pass_expected_pathwise`); hence no `campaign_attacker_count4` and no new D4 statement. Stopped after (1) and the counting half of (2). Out of scope: the real program; any bit figure.
Obligation note: advances the D4 campaign theorem (OWNER-DECISIONS-20261117 item 4, "Still owed"), obligation (i) of round 7 (the trace-level node-consumption lemma for `hashLeaves`, `runLevel`, `runLevels`, `tailB`, `verifyMerged` and the short circuit) and the counting half of obligation (ii). It does not change the proved per-pass bound, so the contract's campaign figure for `Q < 26 k` stays owed. Status: target not yet established.

# RR-KS round 8

Two new modules in `lean/refine/`: `AspisRRKS8Trace`, `AspisRRKS8Count`. No earlier file is edited, no earlier theorem or premise is changed, and nothing constrains what the adversary submits or reads.

## Item 1: the trace-level lemma

`ConsumedBy g x` (`AspisRRKS8Trace.lean:41`): the read `x` is a node frame `nodeInput (children a b)` whose children are the answers of the reads in `g`: either `g = [e]` and the other child is arbitrary (a sibling), or `g = [e, e']` and the children are the answers of `e` and `e'`.

`runLevel_level` (:91). For a fuel, a live list `L`, a list of reads `src` with `L.map snd = src.map snd` and any proof bytes: (a) there are groups `gs` with `gs.flatten` a sublist of `src` and `Forall2 ConsumedBy gs (trace of runLevel)`; (b) if the level returns `some (next, rem)` then the digests of `next` are exactly the answers of the reads of this level. Same induction as the source recursion, one case for the paired step (two live digests) and one for the unpaired step (one live digest and a sibling), plus the early exit when a sibling does not decode (`ask_level`, :59).

`runLevels_chain` (:194). The trace of `runLevels h L nodes` is `levels.flatten` for some levels with `ChainG src levels gss` (:186): the first level consumes a sublist of `src`, each later level a sublist of the reads of the level before it, each answer at most once.

`hashLeaves_sub` (:218): if `hashLeaves` returns `some live`, the digests of `live` are the answers of a sublist of its leaf reads (reads are kept in a reversed accumulator; duplicates of a digest at one index are dropped, a mismatch exits with `none`). `hashLeaves_length` (:257): at most one read per position.

`verifyMerged_shape` (:297): for every `p`, `q`, `kind` and oracle `H`, the trace of `verifyMerged` is `leafTr ++ levels.flatten` with `leafTr.length <= 22`, every element of `leafTr` an answered leaf frame of a position of `sortedAll`, and `ChainG src levels gss` for a sublist `src` of `leafTr`. `tailB_shape` (:275) is the tail (three exits give an empty trace).

What this says about R1's accounting: a node read never consumes a digest from outside its own slot's trace; the digest on the other side is a sibling the proof supplies.

## Item 1': counts of the reads that consume only cached digests

`C` is an arbitrary predicate on reads. A node read is TYPE A for `C` if it is not a `C`-read and every digest it consumes is the answer of a `C`-read. `NCall C levels gss` (`AspisRRKS8Count.lean:47`) says a `C`-read consumes only answers of `C`-reads, at every level.

`level_count` (:52): for one level, `#C-reads + #typeA reads <= #C-digests` among the groups consumed (each read consumes at least one digest, each digest at most once). `chain_count` (:83): along a `ChainG`, `chainA <= #C-reads of src`. `verifyMerged_typeA` (:99): at most `22` type-A reads per merged slot (the source is a sublist of at most `22` leaf reads). `verifyMergedAll_typeA` (:144), `dV_typeA` (:161), `pass_typeA` (:179): a verifier pass is the transcript-row reads followed by at most three slot blocks, each of the shape above; `blocks_typeA_total` (:195): at most `66` type-A reads per pass when every block satisfies `NCall`.

Counts per pass, stated for the application `C x := the address of x was in the table when the pass started`: leaf reads at most `66` (`3 * 22`); node reads at most `909` (round 5, `pass_weight2`); node reads at a cached address cost nothing (`expW_cached`); node reads at a fresh address that consume only cached-address digests (type A) at most `66`, under `NCall`; every other node read at a fresh address consumes at least one digest that is the answer of a fresh-address read. The hypothesis `NCall` fails only if a fresh uniform digest lands on a child of an address already in the table; that is a probability event of size about `|dom T| * 2^-256` per consumed digest and is not bounded here.

## Item 2: where it stops, and the exact obstacles

Not proved: `PassExpected P` for `P` below round 7's value. Three pieces are missing between the counts above and a pass bound, and none is a wrapper around the counts.

(a) The expectation step. A node read at a fresh address weighs at most `labelCap (first byte of the right child)` and at most `zeroCap (last byte of the left child)` (round 7, `node_weight_le`). Both bytes belong to a consumed digest, so the weight of a read is bounded by a function of ONE earlier answer, and by `item 1` that answer is consumed once. The expected weight of a pass then splits into one term per consumed digest, each averaged when the digest is the answer of a fresh-address read. In round 7's `expW` recursion the node read follows its digest's read immediately (`fresh_right_expect`); in a pass other reads lie between them. The lemma needed is a "pending liability" form of `expW`, generic in the program: a program that returns digests with liabilities has expected weight at most its own weight plus the mean liability of the fresh answers plus the liability of the cached ones. This is not written.

(b) The collision event behind `NCall`, and the bounded-table premise (`PassExpected` restricted to tables of size at most `Q + 1111 k`).

(c) A cached digest is NOT charged to the attacker's queries. Analysis (arithmetic by hand, not compiled): a cached digest that is "heavy" (first byte `191` when it is a right child, last byte `0` when it is a left child; each holds for a fraction `1/256` of answers) can be paired in every pass with a new sibling, and each such read is charged up to `capMax` (label 191), against `capMax / 8` for a cached digest that is not heavy and `(23/1024) capMax` in mean for a fresh one. Heavy digests come from every answer in the table, including the `975` answers of each earlier pass (about `7.6` heavy answers per pass in expectation), so their number is not bounded by the attacker's query count `Q`. Consequently the true form of the pass bound is table-dependent: `expW <= P0 + (7/8) * capMax * min (66, h T)` with `h T` the number of heavy digests available in `T`, and no constant `P` below about `2.56 / 2^100` (`0.151 + 843 (23/1024) capMax + 66 capMax / 8 + 66 (7/8) capMax`, with `capMax` between `0.028316` and `0.028322` units of `2^-100`) holds for every table by this accounting. With no heavy digest in the table the same arithmetic gives about `0.921`, which is above the `0.899` that D4 for every `Q` needs (`campaign_D4_all`). These are estimates of what a pass lemma could give; no table with a decoded row-31 frame is constructed in these modules, so no compiled counterexample to a stated bound exists and none is claimed.

## Item 3: the campaign theorem and D4

No `campaign_attacker_count4` is stated: it would restate `campaign_attacker_count3` with a `P` that is not proved. The proved bound is round 7's: `PassExpected (verifierCharge40 + 909 * capMax)` (`pass_expected_pathwise`), per-pass term between `25.8` and `25.9` units of `2^-100`, D4 only in the regime `24.901 k + 0.1 <= 0.97 Q`. The worst ratio between the proved bound and `(Q + k) / 2^100` is therefore about `25.9` (`k` large, `Q` small), unchanged from round 7. The route analysed in item 2 would give at best a table-dependent per-pass term between about `0.92` and `2.56` units; the exact D4 condition from it is not derived because the table-dependent form is not proved. Reading for the owner (analysis, not a theorem): under this accounting a submitted proof is worth up to about `2.6` attacker queries once heavy digests are available, which is the question already raised in the lead review of round 7 (the contract's unit for a submission, or domain separation of Merkle node frames from transcript frames in the verifier).

## Hypotheses of the new theorems

`runLevel_level`, `runLevels_chain`, `hashLeaves_sub`, `hashLeaves_length`, `tailB_shape`, `verifyMerged_shape`: none beyond the stated length equation of digests (`L.map snd = src.map snd`) in the level lemmas. `level_count`, `chain_count`, `verifyMerged_typeA`, `blocks_typeA_total`, `verifyMergedAll_typeA`, `dV_typeA`, `pass_typeA`: an arbitrary `C`; the counting conclusions that bound type-A reads carry `NCall` (or `ok`, which equals `NCall` of the block's levels) as an explicit premise, justified above as the no-collision event. No axiom, no `sorry`; the `#print axioms` output of every new theorem is a subset of `propext, Classical.choice, Quot.sound`.

## Receipts

`RR-KS-ROUND8-RECEIPTS.json` (search path in `RR-KS-ROUND8-LEAN-PATH.txt`, sha256 `e4fd81f4db36838c006314bfdc84ea8bce45b75181e64b1978f0c0675b60fb8d`; `origin/future-version` merged, source revision `ca14a3cf3661d26a6a38dd6623860e008b50bfd3`). Accepted attempts, each exit 0, swap 0, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, wall time at most 3.9 s: `rr-ks-R8Trace-a1`/`e1`, `rr-ks-R8Count-a3`/`e1` (check, emit). Replaced attempts (not cited): `rr-ks-R8Count-a1`, `a2` (a failed omega step, a missing implicit argument) and scratch probes `rr-ks-R8Probe-1` to `20` (not committed; their content is in the modules above). Modules reused, not recompiled: every import, including the round 5 to round 7 objects.

## Obligation list after RR-KS round 8

D4 campaign theorem: reduction to `PassExpected P` DONE (round 7); trace-level node-consumption lemma (obligation (i)) DONE here; counting of reads that consume only cached digests DONE here under `NCall`; OWED: the pending-liability expectation lemma (item 2a), the collision event and bounded-table premise (2b), and the table-dependent pass bound with the heavy-digest term and its campaign-level accounting (2c). The campaign figure for `Q < 26 k` stays owed. Next deliverable: the pending-liability form of `expW` for programs that return digests, then `PassExpected` in the table-dependent form with `h T` as a parameter.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
