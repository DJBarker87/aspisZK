Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through `RR_end_collision_partition` as applied to the round 196 `genN`.
Terminal-arm target: for ONE submitted forgery after `n` observed payments the bound is proved as a model theorem (`RR_end_N_comp_G_ev`, round 224). For a campaign of `k` submitted proofs it is NOT established. Round 228 delivers item 1 (the single-pass view of `genNK` and the classification of its entries), delivers the charging layer of item 2 (the origin-weighted first-read score of the `genNK` log and its bound by the blocks), and does not deliver the FreshKS bound for `genNK`, the port of `ProverFirstPaid`, or any campaign bound (item 3). Status: target not yet established.

# Round 228

Three new modules: `AspisRR228View.lean`, `AspisRR228Class.lean`, `AspisRR228Score.lean`. One object emission of round 227's unchanged `AspisRR227Charge.lean` so that it can be imported. No earlier file is edited; no premise or theorem of an earlier round is changed. `origin/future-version` was merged first; the merge touched none of the modules imported here.

## Where the round stopped

Item 1 is delivered in full. Item 2 is delivered in part: the score and its charging properties on the block view. NOT delivered: `freshKS_pointwise_G` for `genNK` (the pointwise bound of the FreshKS score by `badG`), `first_read_paid_or_reused` and `proverFirstPaid_prodNM` for `genNK`, and the mass of `badG`. Item 3 is not started: no `genNK` bound is proved, so no term of a `genNK` bound exists to be put in units of `2^-100` at `(n, k, Q_H)`; the figures of round 227 for other experiments are unchanged and are not restated here.

## Item 1: the single-pass view of the `k`-submission run

`AspisRR228View.lean`. Blocks `KBlk`: `adv L` (adversary reads), `call S CL v` (round 196's honest call block: sampler segment, simulator segment, visit), `sub L inp ok V` (one submission: the submitted program's reads `L` with origin `adversary`, then the verifier's pass `V` with origin `verifier`, with its input `inp` and verdict `ok`). `GoodK` is round 193's `Good` for the call blocks, with `v.after` the whole later log (later verifier passes included), and `(V, ok) = eval H (verifier D dV inp)` for a submission block.

* `run_subRun`: the run of a submitted program as adversary reads is its own log, output and extended history, with every origin `adversary` and no visits.
* `gameNK_sub_data`, `gameNK_call_data`, `gameNK_ask_data` (and the named forms `gameNK_sub_named`, `gameNK_call_named`): one step of the interleaved game, with all four components of the run explicit.
* `gameNK_blocks`: for every campaign `C : CampNK n k`, every starting counter, history and accumulator with `h.replies.length = j`, tape, oracle and decoder, there is a block list `bs` with: the log of the run is `bs.flatMap log`; the origins are `bs.flatMap orig`; the visits are `bs.flatMap vis`; the outcome's `subs` is `acc ++ bs.filterMap subRec` (the submissions with their verdicts, in order); `proverCalls = j + #call blocks`; `#call blocks = n`; `#sub blocks = k`; `GoodK tape D H bs j`.
* `genNK_blocks`: the same for `genNK` itself.

`AspisRR228Class.lean`. `genNK_entry_class` is `genN_entry_class` (round 223) for `genNK`: every entry of the log is an adversary read, a verifier read inside the pass of one submission block (with `(V, ok) = eval H (verifier D dV inp)` and the index inside the pass), a sampler entry whose address is not live, or a simulator entry of one honest call `m < n` whose address is a leaf address, a tree-node address of the whole log, a challenge input, or the step of that honest call's chain in the whole log. Supporting: `index_blockK`, `entry_owner_blocksK`, `good_splitK`, `good_sub_splitK`.

What these establish: model theorems about the log, origins, visits and verdicts of `genNK`. What they do not: no probability is bounded; they say nothing about FreshKS, about `Reused`, or about decodable reads.

## Item 2 (part): the origin-weighted score (`AspisRR228Score.lean`)

`wK wA wV` charges an entry `wA` at origin `adversary`, `wV` at origin `verifier` and `0` at `sampler` and `simulator`; `wA`, `wV` are parameters. `kScore` is round 227's `campCharge` of the log with its origins (`kScore_eq`).

* `kScore_le_blocks`: the score of the log of any block list is at most the sum of the blocks' own bounds `ownB` (round 227's `fscore_join_le` on the segments `blockSeg`; `flat_zip`, `block_own_le`).
* `kScore_le`: for every campaign, tape, oracle and decoder, the score of the `genNK` log is at most `wA` times the number of adversary-origin entries plus `passSum`, the sum over the submissions in order of `passCharge`, the isolated charge of the verifier pass on that submission's input (`ownB_sum`, `count_adv_flat`).
* `genNK_charged_once`, `charged_once_split`, `genNK_once_blocks`: every address is charged at most once over the whole run, and for every split `bs = pre ++ b :: post` of the block view the charges of `pre`, `b` and `post` add up to at most one for each address; an address that an earlier block read is charged nothing in `b` (`later_block_not_charged`).

What this establishes: the first-read charging of the whole run is bounded by the adversary's own reads plus the passes' own isolated charges, whatever the interleaving; a start first read by pass `j` is charged at pass `j` and nowhere later. What it does not: it does not say that the FreshKS event of any submission is bounded by `kScore`, and it chooses no numeric `wA`, `wV`.

## Why the remaining items are not a rerun of round 224

* `first_read_paid_or_reused` (round 224) is false as worded for `genNK`: the second pass of `twice inp` reads at an address whose first read is an earlier VERIFIER pass (round 226, `repeat_second_pass_first_read_verifier`, compiled). The corrected disjunction needs a fifth case, "first read by an earlier verifier pass, charged there". The new `genNK_entry_class` lists exactly the origin of each first reader, so the case split is available; the argument that closes it is not written.
* `genN_forged_rows_chained_PL`, on which round 224 relies, places the forged rows after the prover log at offset `(gameN log).length`. In `genNK` the pass of submission `i` sits at offset `plenK pre + L.length` and later honest blocks may follow it; the single-pass view of submission `i` is the prefix of the block list up to and including pass `i`, with the earlier passes counted as prover reads. Reusing `genN` on that prefix by turning earlier passes into adversary reads is blocked at the type level: `CampN n` fixes the number `n` of honest calls before the single `submit`, while in `CampNK` the number of calls before submission `i` depends on the replies.
* The next deliverable is therefore the port of `genN_forged_rows_chained_PL`, `honest_read_forged_binding_vis` and `first_read_paid_or_reused` to the prefix of `genNK` at submission `i` (using `genNK_entry_class`), with the fifth case; then `ProverFirstPaid` on the prefix view, then `freshKS_pointwise_G` for `genNK`, then the mass.

## Obligations after round 228

1. to 8. as after round 186.
9. one submission: `RR_end_N_comp_G_ev` (model); campaign model `genNK` (round 226); first-read charging lemma (round 227); single-pass view and entry classification of `genNK` (round 228, `genNK_blocks`, `genNK_entry_class`); origin-weighted score and its bound by the blocks (round 228, `kScore_le`, `genNK_once_blocks`). Campaign bound open: the first-read argument with the earlier-pass case, `ProverFirstPaid` and the FreshKS pointwise bound for `genNK`, the mass of `Ev` over a `genNK` log.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 224 for one submission; for `k` submissions open (same as 9).
14. as after round 191.
15. as after round 196.

## Receipts

`RR-LEAN-ROUND228-RECEIPTS.json`; search path `RR-LEAN-ROUND228-LEAN-PATH.txt`. Compiles `AspisRR228View.lean` (`rr-r228-View-a8`), `AspisRR228Class.lean` (`rr-r228-Class-a2`), `AspisRR228Score.lean` (`rr-r228-Score-a3`), and object emissions of the unchanged `AspisRR228View.lean` (`rr-r228-View-emit1`), `AspisRR228Class.lean` (`rr-r228-Class-emit1`) and `AspisRR227Charge.lean` (`rr-r228-Charge227-emit1`): exit 0, swap 0, cgroup MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, peak RSS about 4.8 GiB, wall time between 3 and 7 seconds; `#print axioms` of every theorem is `[propext, Classical.choice, Quot.sound]` or a subset. No `sorry`, no axiom, no `set_option` other than `autoImplicit false`. Raised limits: none. Development attempts not cited: `rr-r228-View-a1` to `a7`, `rr-r228-Class-a1`, `rr-r228-Score-a1`, `a2` (elaboration errors, a missing import object, no memory kill). Reused: every import outside this round.

Source sha256: `AspisRR228View.lean` 7fbf7a334f024dedaae0ac3bf612a61afc8e200c3a53ecbbf959a5c31116a24f; `AspisRR228Class.lean` 0810acfd623fb9843a096bc60583f536629afe9c5493f650366123636d9b593f; `AspisRR228Score.lean` 80d1ef9e71c00db2c573f81d588d3b8b00b8a265e538a4ff991df1d2f9b79528.

## Hypotheses

* `kScore_le`, `kScore_le_blocks`, `block_own_le`, `ownB_sum`: `0 <= wA` and `0 <= wV` (the weights are nonnegative; `ownB_sum` needs none).
* All other theorems of the round: none beyond their arguments. No premise restricts what the adversary submits or queries.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
