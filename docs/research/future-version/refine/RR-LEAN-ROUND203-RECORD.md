Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment `genN` (round 196's `RR_end_collision_partition_N_average`, whose `terminal` premise is the mass of `Round170.chargedTerminal` at `N` calls, at most `threeTermN`).
Terminal-arm target: NOT proved. This round delivers item 1 (the N-call first-read budget, the honest-run classification, and their discharge in the four named theorems and in the plug) and the first part of item 2 (the staged first-bad mean is at most the sampled fresh chain plus the non-fresh chain, at the staged table). The bound of the non-fresh chain by the charged events, the trees-first reorder, `terminal_N` and its plug were not reached. The `terminal` premise stays a premise.

# Round 203

Four new modules in `lean/refine/` (`AspisRR203Budget`, `AspisRR203Honest`, `AspisRR203Discharge`, `AspisRR203Split`); no earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries (a query-count budget on the adversary's reads is used, as in round 196). No counterexample was found. No new term enters the charging table. Status: target not yet established.

## Item 1: the first-read budget for N calls

`AspisRR203Budget.lean`:
- `jointLog_length` (Budget:31): the read list of one honest call, `Round163Core.jointLog`, has `cellCount 18 + 75 = 524362` entries (`524287 + 75`).
- `blocks_length` (Budget:36): for canonical blocks `bs` with `Good tape H bs k`, the log length is the number of adversary-origin entries of `bs.flatMap Blk.orig` plus the number of call blocks times `traceLenPerCall`. Each call block is the sampler segment (`262144 + 1 = 262145` entries, `sampleN_length`) and the simulator segment (`524362` entries): `traceLenPerCall = 786507`.
- `genN_budget` (Budget:68): for every `n`, tape, campaign `C : CampN n` (queries and honest calls in any order, any submitted input), decoder, oracle `H` and `Q_H` with
  `((run H (game .. (C.toAdv 0) ..)).2.2.1.filter (· = Origin.adversary)).length <= Q_H`
  the first reads of the erased run satisfy `firstReads emptyTable (eval H (erase (genN tape C D))).1 <= Q_H + traceLenN n + 1111`, with `traceLenN n = n * 786507`; the `1111` is `AspisR33.verifier_issued` for the terminal verifier. `genN_budget_Qc`: the same with round 191's `Qc n = n * 787063` in place of `traceLenN n` (`trace_vs_first`).
  Counts: adversary `<= Q_H` (the premise), sampler `n * 262145`, simulator `n * 524362`, verifier `<= 1111`. First reads are bounded by the log length, so no per-origin first-read count is claimed beyond the log length.

`AspisRR203Honest.lean`:
- `call_index` (Honest:25): the visit at index `i` of the canonical blocks has `i` earlier replies and every instance id carried by its private run has attempt `i` (`Round163Core.joint_ids`; `baseN i` has instance `(i, 0)`).
- `honest_runsN` (Honest:61): `Round95.HonestRunsClassified (callCodeN tape) (run H (genN tape C D)).2.2.2` for every `n`, tape, campaign, decoder and oracle: `callN_classified` (round 191) together with `InstancePerCall` from `call_index`. This was not given by `saved_exactN` (which classifies saved leaves, not the instance-per-call clause); it is new here.

`AspisRR203Discharge.lean`: `AdvReads tape C K Q_H` (the adversary-origin count on oracle `K` is at most `Q_H`), `AdvBudgetN C Q_H` (the same for every tape `extTape t` with `t` injective and every oracle; the premise `advBudget` of round 196's plug), `QN n Q_H = Q_H + traceLenN n + 1111`.
- `budget_of_adv`, `budgetN_of_adv`: `genN_budget` in the two premise shapes.
- `alias_in_collision_adv` (round 201's `alias_in_collision`), `salt_noninj_collision_adv` (round 199's), `treeAlias_Ktau_adv` (round 202's), `staged_split_adv` (round 199's `staged_split`), `charged_terminal_domination_N_adv` (round 202's): the statements of the earlier theorems with the consumer's first-read budget premise replaced by `AdvReads` / `AdvBudgetN` and `Q := QN n Q_H`. Before: premise `firstReads emptyTable (eval K (erase (genN tape C D))).1 <= Q` (per oracle) or `forall t injective, forall H, ... <= Q`. After: the adversary read count `<= Q_H`; the conclusion's `Q` is `QN n Q_H`. The earlier theorems are unchanged.
- `RR_end_collision_partition_N_average_adv`: round 196's averaged END bound with the premises `honest` and `budget` removed (`honest_runsN`, `genN_budget`) and `Q := QN n Q_H`. Remaining premises: `viewBudget`, `advBudget`, `inventory` (round 160's `FreshSaltInventory`), `terminal`, `0 <= eps_terminal`. Conclusion: `mean_t weakMass <= mean_t [injective t] lazyMean .. FreshKS + (Q_H + QSc n + 1111) * (C(264,22) / C(262144,22)) + eps_terminal + collisionEps (QN n Q_H) + sum_m (Qv m + 262144 Qv m) / 2^256 + C(n,2) / 2^256`.

## Item 2 (first part): staged first-bad against the chain

`AspisRR203Split.lean`:
- `staged_noParents` (Split:39): the staged table `stagedTau tau labels` has no entry at an internal node address (derivation addresses have 138 bytes, leaf addresses 514, node addresses 65).
- `fbV labels D` (Split:57), `staged_fb_eq` (Split:66): the first-bad indicator of round 202's `terminalFirstBadN` is a score on the view `(log, outcome)` of the erased run, and `lazyMean (materialize (genN ..)) cur [terminalFirstBadN]` equals `lazyMean (erase (genN ..)) cur fbV`.
- `erase_le_chain` (Split:84): for every table `cur` and score `F` with values in `[0,1]`, `lazyMean (erase (genN tape C D)) cur F <= lazyH .. 0 .. (finY tape D F) + lazyH .. 1 .. (fun _ _ => 0)` (round 201's `genN_chain` with `lazyG_le_split`).
- `fresh_chain_sampled`: `lazyH .. 0 = sampH .. 0` at a table without node entries (`chain_lawH`, `Extends` for `cur = installed`).
- `staged_fb_le_split` (Split:107): for every `n`, campaign, decoder, `tau`, `labels`: the staged first-bad mean (the integrand of `charged_terminal_domination_N`) is at most `sampH TT (stagedTau tau labels) 0 .. (finY .. (fbV labels D))` (the fresh chain, tree cells drawn independently) plus `lazyH TT (stagedTau tau labels) 1 .. (fun _ _ => 0)` (the mass of "some tree stage is not fresh").

What this establishes: the comparison of the staged first-bad mass with the fresh chain, with the non-fresh part isolated as one chain. What it does not: a bound on that non-fresh chain. `not_fresh_cases` (round 201) splits one failed stage into an in-tree alias, an earlier tree log (cross-call, inside `Collision` by `treeAlias_Ktau_adv`) and a non-installed address already read; the last case needs `nodeHit_partial` (averaged over the labels of the call) and `TouchLab` applied at chain level, so that the view before stage `m` is independent of call `m`'s labels on the no-touch branch. That step, and format-disjointness of the non-tree honest reads (semantic phase, opening replays) from tree addresses, are not proved.

## Not reached

Item 2 remainder (bound of the non-fresh chain by `TouchLab`, `NodeHit`, seed test, seed collision, `Collision`); item 3 (trees-first reorder onto `kernel_XN`'s carrier, `terminal_N`, its plug). The N-call END bound is therefore not stated with the terminal arm; the conditional form is `RR_end_collision_partition_N_average_adv` above. Next deliverable: a per-stage union bound for `lazyH .. 1 .. 0` (value `1` on a non-fresh stage), the stage failure split by `not_fresh_cases`, the label average of `nodeHit_partial` at stage `m` using the reference oracle of round 199 on the no-touch branch, then the reorder.

## Charging table after round 203

Unchanged from round 202: `C(n,2)/2^256` (seed collision), `sum_m (Qv m + 262144 Qv m)/2^256` (derivation address or salt leaf read early), `Round159.collisionEps Q` (now at `Q = QN n Q_H`), `sum_m (Qv m + 262142 Qv m)/2^256` (`TouchLab`), `sum_m Qv m * 262143/2^256` (`NodeHit`).

## Hypotheses of the new theorems

`jointLog_length`, `blocks_length`, `call_index`, `honest_runsN`: none beyond `Good` for `blocks_length` and `call_index` (supplied by `genN_blocks`). `genN_budget`, `genN_budget_Qc`, `budget_of_adv`: the adversary read count at most `Q_H`. `*_adv` theorems: `AdvReads` / `AdvBudgetN`, plus the premises of the theorem they restate. `RR_end_collision_partition_N_average_adv`: as listed above. `staged_noParents`, `staged_fb_eq`, `erase_le_chain`, `fresh_chain_sampled`, `staged_fb_le_split`: none.

## Receipts

`RR-LEAN-ROUND203-RECEIPTS.json` (search path in `RR-LEAN-ROUND203-LEAN-PATH.txt`). Accepted attempts: `rr-r203-Budget-a2` (check, exit 0), `rr-r203-Budget-e1` (emit, exit 0), `rr-r203-Honest-a2` (check, exit 0), `rr-r203-Honest-e1` (emit, exit 0), `rr-r203-Discharge-a1` (check, exit 0), `rr-r203-Split-a2` (check, exit 0); each with swap 0 and cgroup caps MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Replaced attempts (no result claimed): `Budget-a1`, `Honest-a1`, `Split-a1` (exit 1, source repaired). Dependency object of an earlier round's unchanged source emitted so that the new modules could import it: `rr-r203-dep202Terminal-e1`. `#print axioms`: all theorems above, `[propext, Classical.choice, Quot.sound]`, except `jointLog_length`, `[propext]`.

## Obligation list after round 203

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls OPEN; the first-read budget for `N` calls (`genN_budget`) and the honest-run classification (`honest_runsN`) DONE and discharged in `staged_split`, `alias_in_collision`, `salt_noninj_collision`, `charged_terminal_domination_N` and the plug; staged first-bad against the sampled fresh chain plus the non-fresh chain (`staged_fb_le_split`) DONE; open: bound of the non-fresh chain by the charged events, the trees-first reorder onto `XN n tree`, `terminal_N` and its plug, then the mechanical restatements.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 196; the `terminal` premise of `RR_end_collision_partition_N_average` OPEN; FreshKS at `N * 786,507 + Q_H` OPEN; the first-read budget premise of `staged_split` for `N` calls DONE (`staged_split_adv`).
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
