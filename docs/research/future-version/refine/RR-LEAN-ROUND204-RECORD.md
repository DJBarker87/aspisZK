Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment `genN` (round 196's `RR_end_collision_partition_N_average`, whose `terminal` premise is the mass of `Round170.chargedTerminal` at `N` calls, at most `threeTermN`).
Terminal-arm target: NOT proved. This round delivers the generic first step of item 1: the non-fresh chain is at most the sum over stages of the sampled failure at that stage. The per-stage bounds by the charged events (`TouchLab`, `NodeHit`, seed test, seed collision, `Collision`), the trees-first reorder (item 2) and `terminal_N` with its plug (item 3) were not reached. The `terminal` premise stays a premise.

# Round 204

One new module in `lean/refine/` (`AspisRR204Union`); no earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries. No counterexample was found. No new term enters the charging table. Status: target not yet established.

## Item 1 (first part): union over the stages of the non-fresh chain

`AspisRR204Union.lean`, for every tree `T`, installed table, stage program `mid`, address function, update and chain length `k`:
- `nfL T installed mid addr y cur` (Union:47): the lazy mean, over the stage program `mid y` and then the honest tree at the leaf addresses `addr y m.2`, of `1` when the tree log is not `PartialFresh installed u` at the cache `u` after the stage program, and `0` otherwise. `nfS` (Union:55): the same with the tree cells drawn independently (`PartialTree.Samples`).
- `nfL_eq_nfS` (Union:63): for `installed` with no entry at a node address and `Extends installed cur`, `nfL = nfS` (round 201's `tree_at_cache_bad` with score `0` and value `1`).
- `chain_lawH2` (Union:76): round 201's `chain_lawH` with the final score allowed to differ between the lazy and the sampled chain on every table that extends `installed` (`fin y c = fin' y c` under `Extends installed c`); same induction. Round 201's statement is the case `fin' = fin`.
- `lazyMean_finsum`, `lazyMean2_finsum`, `lazyH_nonneg`, `nfL_nonneg`: linearity over a finite sum of the lazy mean, and nonnegativity.
- `union_stage` (Union:168): `lazyH T installed 1 mid addr upd k y cur (fun _ _ => 0) <= sum_{j<k} lazyH T installed 0 mid addr upd j y cur (nfL T installed mid addr)`. Before: round 203's non-fresh chain, a single chain with value `1` on the first non-fresh tree stage. After: the sum over `j` of the chain of `j` stages (value `0` on an earlier failure, so every earlier stage is fresh) followed by the failure indicator of stage `j+1`. This is the union bound over the first failing stage; no probability is estimated.
- `union_stage_samp` (Union:240): the same with `sampH .. 0 .. j y cur (nfS ..)` in each summand, for `installed` with no entry at a node address and `Extends installed cur` (`union_stage` with `chain_lawH2` and `nfL_eq_nfS`).
- `nonfresh_chain_le`: the instance at the `genN` chain (round 201's `TT`, `midY`, `addrY`, `updY`, start `St.fresh C 0 [] [] 0 Round168.Fixed.initial`) at the staged table `stagedTau tau labels` (round 203's `staged_noParents`, `Extends` by identity): `lazyH TT (stagedTau tau labels) 1 .. n .. (fun _ _ => 0) <= sum_{j<n} sampH TT (stagedTau tau labels) 0 .. j .. (nfS TT (stagedTau tau labels) (midY (tapeOf tau)) (addrY (tapeOf tau)))`.
- `staged_fb_le_sum`: round 203's `staged_fb_le_split` with its non-fresh chain replaced by that sum: for every `n`, campaign, decoder, `tau`, `labels`, the staged first-bad mean is at most `sampH .. 0 .. (finY .. (fbV labels D))` (the sampled fresh chain) plus `sum_{j<n} sampH .. 0 .. j .. nfS`.

What this establishes: the non-fresh mass is reduced to `n` per-stage failure masses, each evaluated with the tree cells of the failing stage independent given the view and cache before it and every earlier stage fresh. What it does not: any bound on a stage mass. Charged terms in this round: none.

## Not reached, and where the obstruction is

(1) remainder. The failure of `PartialFresh` at a stage splits by round 201's `not_fresh_cases` into an installed-value mismatch (impossible for `PartialTree.log`, whose leaf entries at installed addresses carry the installed value, and the node addresses have no installed entry), a non-installed address already a key of the cache, or an alias inside the log. The alias branch is `Collision` (rounds 201, 202). A cache hit on a non-installed leaf address is round 195's outside event. A cache hit on a node address is `NodeHit` (round 201's `nodeHit_partial`), which is an average over the hidden labels of call `m`: its view list is fixed and independent of the labels. At chain level the view before stage `m` is the cache `u` of the chain state, so the missing step is to show that, on the no-`TouchLab` branch, the cache `u` at stage `m` of the chain equals the cache of the reference run with call `m`'s label block zeroed (round 198's `view_ref`, `fresh_labels_flat`), and to relate `y.2 ++ m.1` (the chain log) to `viewN` of the experiment under `Kst tau labels H`. That identification, the accounting of the cache size by the first-read budget, and the label average of `nodeHit_partial` inside `sampH` are not proved, and none of `TouchLab`, `NodeHit`, seed test, seed collision or `Collision` is applied at chain level. Overlaps (`NodeHit` with the `kernel_XN` guard term, `Collision` with the outside term) are not subtracted; they remain safe over-counts.
(2) The trees-first reorder of the fresh chain onto `kernel_XN`'s carrier: not started.
(3) `terminal_N` and its plug: not started. The remaining premises of `RR_end_collision_partition_N_average_adv` are unchanged: `viewBudget`, `advBudget`, `inventory` (round 160's `FreshSaltInventory`), `terminal`, `0 <= eps_terminal`. The N-call bound remains the conditional form recorded in round 203; no new bound is stated.
Next deliverable: the cache-equals-reference-view identification along the chain at the staged table, then the per-stage label average using `nodeHit_partial`.

## Charging table after round 204

Unchanged from round 203: `C(n,2)/2^256` (seed collision), `sum_m (Qv m + 262144 Qv m)/2^256` (derivation address or salt leaf read early), `Round159.collisionEps Q` (at `Q = QN n Q_H`), `sum_m (Qv m + 262142 Qv m)/2^256` (`TouchLab`), `sum_m Qv m * 262143/2^256` (`NodeHit`).

## Hypotheses of the new theorems

`union_stage`, `chain_lawH2` (beyond its relation `hf` between the two final scores, required only on tables that extend `installed`), `lazyH_nonneg` (`0 <= bad`, `0 <= fin`), `nfL_nonneg`, `lazyMean_finsum`: none beyond those shown. `nfL_eq_nfS`, `union_stage_samp`: `installed` has no entry at a node address and `Extends installed cur`. `nonfresh_chain_le`, `staged_fb_le_sum`: none.

## Receipts

`RR-LEAN-ROUND204-RECEIPTS.json` (search path in `RR-LEAN-ROUND204-LEAN-PATH.txt`). Accepted attempts: `rr-r204-Union-e1` (emit, exit 0) and `rr-r204-dep203Split-e1` (emit of round 203's unchanged `AspisRR203Split`, so that the new module could import it), each with swap 0 and cgroup caps MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Replaced attempts (no result claimed): `Union-a1` (exit 1, source repaired), `Union-a2`, `Union-a3` (exit 0 on earlier versions of the file), `Union-a4` (exit 1, source repaired). `#print axioms`: every theorem above, `[propext, Classical.choice, Quot.sound]`.

## Obligation list after round 204

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls OPEN; the non-fresh chain reduced to `n` sampled stage failures DONE (`nonfresh_chain_le`, `staged_fb_le_sum`); open: the per-stage bounds by the charged events at chain level, the trees-first reorder onto `XN n tree`, `terminal_N` and its plug, then the mechanical restatements.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 203.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
