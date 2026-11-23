Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to `genN`.
Terminal-arm target: NOT established. Round 217's `RR_end_N_comp_F` remains the strongest proved terminal-arm statement. This round proves that the restricted endpoint `HitInPrefix40Adv` follows from a corrected obligation `ProverFirstPaid` (item 3), proves the address-level root binding used by the faithful-decode argument (item 1, partial), and does not prove `HonestStartsInert`, `ProverFirstPaid`, or the decode statements of items 1 and 2. Status: target not yet established.

# Round 219

Five new modules in `lean/refine/`: `AspisRR219First.lean`, `AspisRR219Data.lean`, `AspisRR219Start.lean`, `AspisRR219Prover.lean`, `AspisRR219Bind.lean`. No earlier file is edited, no earlier premise or theorem is changed. `origin/future-version` was merged before compiling (fast-forward).

## Where the round stopped

Item 1 (faithful decode of the honest chain's 34 live frames): not delivered as a decode statement. Delivered: the binding half at the level of addresses, `chain_binding_root` (below). Item 2 (`Ev` node frames): not delivered; the obligation below takes the freshness predicate `Fresh` as a parameter, so `not Ev` can be placed in it, and the node reads then fall under round 216's `Ev` charge; this is a plan, not a proved step. Item 3: `HonestStartsInert` is neither proved nor refuted. It is replaced by a corrected statement, see the next section; the corrected statement is not proved either. The restated theorem `RR_end_N_comp_G` is not stated: its only new premise would be the open obligation.

## Why `HonestStartsInert` as worded is not the statement the argument supports

`HonestStartsInert` (round 218, `AspisRR218Hit.lean:55`) concludes `not prefixHitHon`: no honest-origin start of the charged trace has a chain that reaches the classifier. The premises (accepted, no collision, `Fresh`, a hit of the forged proof's own rounds) concern the forged proof only. A decode statement for the honest frames cannot give the conclusion, because the conclusion is about the bad event of the honest call's own chain (its own challenges against its own messages), which the forged proof's hit does not constrain. It would follow from "honest transcripts are never bad", a completeness property of the honest prover's messages that is not among the proved facts; it was neither proved nor refuted here, and no counterexample was compiled (a counterexample would need an accepted forged run with a bad round in the real model).

What the informal argument supports is narrower: the START that carries the forged hit is not first read by an honest call. Round 33's `StartChargeHit.hit_implies_chain` produces that start (the first-cell address `a` of a row `n` of the forged proof) and then forgets it by passing to `hitsChain3`. Item 3 below keeps it.

Change of statement. Before: `HonestStartsInert` quantifies over every honest start. After: `ProverFirstPaid` (`AspisRR219Prover.lean`) quantifies over the one address `a` for which `ForgedStartData` holds (a first cell of a forged row, read in the charged trace, decoded by `decFinal`, chain reaching the classifier) that the prover trace reads, and concludes that the first read of `a` is paid. Premises, carriers and the failure event are those of `HitInPrefix40Adv`; the conclusion is about a first read instead of all honest starts.

## Item 1 (partial): the root binding

`AspisRR219Bind.lean`:

* `start_root` (`:22`): `Fixed.semanticStartAddress x a = Fixed.semanticStartAddress y b` implies `a = b`.
* `chain_binding_root` (`:31`): round 77's `chain_binding` with the first roots in the conclusion: two equally phased chains (`ChainAt`) of one consistent view whose states at phase `n` are equal have equal public bytes, equal first roots `c1 = c2`, and (from row 55) equal tags, unless the all-address collision `Coll` holds.

What it establishes: for chains of the same trace, an equal duplex state at one phase determines the first root. What it does not: it does not decode anything and does not mention `decFinal`; it needs both frames as `ChainAt` chains of one log, equal phase, and the event `Coll` (the link from `binaryCollision` to `Coll` is not proved here). Not done: the forged row frames as `ChainAt` chains of the charged trace; equality of bytes across different phases (round 83's `overlap_alone_not_coll` shows equal input grammars alone do not give `Coll`); the classification of honest-origin first reads of decodable addresses as the 34 live chain frames or `Ev` node reads, which rounds 215 and 216 give for counts and for the dead shapes (`decFinal_none_derivation`, `decFinal_none_leaf`, `advance_dead`, `node_decodes_class`) but not as a statement about first reads in `prodNM`.

## Item 3 (reshaped): the reduction

`AspisRR219First.lean`:

* `firstMark H a q` (`:26`): the mark of the first read of `a` on the path of `H` through the marked tree `q`.
* `hit_of_first_paid` (`:30`): if `a` is read, `t a = none`, the first read of `a` is paid, and the chain decoded at `a` reaches `bad`, then `MarkedMass.Hit dec bad q t` holds on the path trace. The marked analogue of `hitsChain3_of_first`.

`AspisRR219Data.lean`:

* `forged_start_data` (`:36`): `StartChargeHit.hit_implies_chain` with the existential kept: the hit gives a row `n < pr.r`, its first cell `a`, `a` read, a decoded chain at `a`, and `bad` on the forged prefix.
* `forged_start_data40`: the same for `AspisR33.CleanRun.hit_implies_chain` (decoder `decFinal`, rows `n < 40`, `chainR33`).

`AspisRR219Start.lean`:

* `forgedFirst`, `ForgedStartData D P H a`: the start data on the charged trace.
* `forged_start_charged`: round 33's `hit_in_prefix40` with the start kept: on an accepted, collision-free run with a hit of the classifier on the forged rounds, some `a` satisfies `ForgedStartData`.
* `ForgedStartPaid`: for every such `a`, `firstMark H a (chargedM D Pm) = true`.
* `hitInPrefix40Adv_of_forgedStartPaid`: `ForgedStartPaid` implies `HitInPrefix40Adv` (hypothesis `hq` as in round 33).

`AspisRR219Prover.lean`:

* `firstMark_mbind`, `firstMark_liftM_true`: the first mark of a sequenced tree; the verifier rows are all paid.
* `ProverFirstPaid`: `ForgedStartPaid` restricted to addresses the prover trace reads.
* `forgedStartPaid_of_proverFirstPaid`: `ProverFirstPaid` implies `ForgedStartPaid`.

Chain of reductions, all compiled: `ProverFirstPaid` implies `ForgedStartPaid` implies `HitInPrefix40Adv` (round 218's `prefixHitAdv_mass_prodN` then bounds the mass). `ProverFirstPaid` is the open obligation. Its remaining content, as far as read: if the first read of `a` is an honest call's (sampler or simulator origin) and `decFinal` decodes `a`, then `a` is one of the honest chain's live frames or an `Ev` node read (rounds 215, 216), and by `chain_binding_root` the forged chain shares the honest call's first root (`Reused`, excluded by `Fresh`) unless `Coll`; the missing steps are listed under item 1.

Satisfiability of `ProverFirstPaid` was not checked; it has not been exhibited for `prodNM`.

## Sizes (units of 2^-100), conditional

No restated theorem exists, so these are round 218's displayed arithmetic under the open condition `ProverFirstPaid` for `prodNM` (definitions unchanged; `capMax` between 0.028316 and 0.028322, `verifierCharge40` between 0.150 and 0.15068): at `n = 1, Q_H = 0`: 0.150 to 0.1507; at `n = 1000, Q_H = 0`: 0.150 to 0.1507; at `n = 1000, Q_H = 2^40`: 3.1133 * 10^10 to 3.1140 * 10^10 (almost all `Q_H * capMax`). No per-payment term in those figures. Without the condition the proved bound is round 217's, about 0.1636 units per observed payment. These figures are not a theorem of this round. No bit figure.

## What this establishes and what it does not

Established (model level, compiled): the first-mark bridge `hit_of_first_paid`; the start-keeping form of round 33's hit lemma (`forged_start_charged`); the reduction `ProverFirstPaid` implies `HitInPrefix40Adv`; the root binding `chain_binding_root` for `ChainAt` chains.

Not established: `HonestStartsInert` (not proved, not refuted); `ProverFirstPaid`; the faithful decode of the 34 live frames; the `Ev` node frames; the restated `RR_end_N_comp_G`; the real program; any bit figure.

## Hypotheses

`hit_of_first_paid`: none beyond the stated read, freshness and decode data. `forged_start_data`, `forged_start_data40`: the premises of the copied library lemmas. `forged_start_charged`: `hq` and the accepted, collision-free, hit premises of `HitInPrefix40`. `hitInPrefix40Adv_of_forgedStartPaid`: `hq` and `ForgedStartPaid`. `forgedStartPaid_of_proverFirstPaid`: `ProverFirstPaid`. `chain_binding_root`: as `chain_binding`.

## Receipts

`RR-LEAN-ROUND219-RECEIPTS.json`; search path `RR-LEAN-ROUND219-LEAN-PATH.txt`. Cited attempts, each exit 0, swap 0, cgroup MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, peak RSS about 4.4 to 4.8 GiB, each 2 seconds or less: `rr-r219-First-a3` (compile), `rr-r219-First-a4` (emit); `rr-r219-Data-a6`, `rr-r219-Data-a7` (emit); `rr-r219-Start-a2`, `rr-r219-Start-a3` (emit); `rr-r219-Bind-a1`; `rr-r219-Prover-a3`. `#print axioms` of every new theorem: `[propext, Classical.choice, Quot.sound]` or a subset. No raised heartbeat, recursion or memory limit and no `set_option` other than `autoImplicit false` and the two `backward.isDefEq` options that the copied round-33 modules also set. Development attempts not cited: `First-a1`, `First-a2` (a2 ran before an edit had applied), `Data-a1` to `a5`, `Start-a1`, `Prover-a1`, `a2`; each failed on a named elaboration error (a rewrite whose motive depended on a `Fin`, a missing `open`, an ambiguous `erase`, a changed rewrite direction) and was fixed in the next attempt. Reused, not recompiled: every import.

## Obligation list after round 219

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls: `RR_end_N_comp_F`; open: realisation of root vectors; the per-payment term is removed only if `ProverFirstPaid` is proved.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. FreshKS term for `N` calls: `mean_freshKS_N_F`; the adversary-or-verifier-origin hit mass is `prefixHitAdv_mass_prodN`; `hitInPrefix40Adv_of_forgedStartPaid` reduces `HitInPrefix40Adv` to `ForgedStartPaid`, and `forgedStartPaid_of_proverFirstPaid` to `ProverFirstPaid`; open: `ProverFirstPaid` (honest-origin first reads of decodable addresses are the live chain frames or `Ev` node reads; the forged row frames as `ChainAt` chains; cross-phase frame equality; `binaryCollision` to `Coll`), then the restated FreshKS bound. `HonestStartsInert` is superseded by `ProverFirstPaid` as the statement the argument needs.
14. as after round 191.
15. as after round 196.
