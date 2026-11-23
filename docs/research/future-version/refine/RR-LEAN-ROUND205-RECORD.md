Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment `genN` (round 196's `RR_end_collision_partition_N_average`, whose `terminal` premise is the mass of `Round170.chargedTerminal` at `N` calls, at most `threeTermN`).
Terminal-arm target: NOT proved. This round delivers the bridge of item 1 in full and, for item 2, reduces the complete-oracle stage failure to three named events without bounding any of them. Items 2 (bounds by `TouchLab`, `NodeHit`, seed test, `Collision`) and 3 (trees-first reorder, `terminal_N` and its plug) were not reached. The `terminal` premise stays a premise.

# Round 205

Six new modules in `lean/refine/` (`AspisRR205Pre`, `Canon`, `View`, `Ref`, `Fail`, `Lift`); no earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries. No counterexample was found. No new term enters the charging table. Status: target not yet established.

## Item 1: the bridge between the chain description and the complete-oracle description

`AspisRR205Pre.lean`
- `chainPre T mid addr upd k y` (Pre:32): the program that runs `k` full stages from `y` and then the stage program of the next stage; its result is the last state and the last stage output, its log (the view's log) is the whole log of the run so far.
- `lazyG_pre` (Pre:47): for every tree, installed table, stage program, address function, update, `k`, `y`, `cur`: `lazyG .. k y cur (nfL ..) = lazyMean (chainPre .. k y) cur (fun v => lazyMean (program (addr v.2.1 v.2.2) T) (cacheWrites v.1 cur) (fun l => if PartialFresh installed (cacheWrites v.1 cur) l.1 then 0 else 1))`. The chain with the failure of the next tree as its final score is the lazy mean of one program.
- `lazyH_le_lazyG` (Pre:98): for a nonnegative final score, the chain with the freshness indicator (value `0` on a failure) is at most the chain without it.

`AspisRR205Canon.lean`, `AspisRR205View.lean` (item (b)): the chain log equals `viewN` under the staged oracle.
- `chain_eval` (Canon:151, no hypothesis): the log and last stage output of `chainPre` on any oracle `K`, from any start state, are `chainSpec`, the recursion on the stage count in terms of the evaluations of `adv0`, the tree and `postN` (`adv0_spec`, `midS_eval`, `stepC_eq`, `histReply_gen`).
- `preSpec_viewN` (View:57) and `chainSpec_fresh` (View:138), for `m < n`: from a fresh campaign state `chainSpec m` is `preSpec` (the recursion of round 198's `phasedLog`, stopped after the sampler of call `m`), and `(viewN tape K C m).1 ++ (stepP tape K (k + m)).1 = preSpec ..`.
- `chain_prefix_log` (View:176): for every tape, oracle `K`, campaign `C : CampN n`, `m < n`: the log of `chainPre TT (midY tape) (addrY tape) updY m` at the start state of `genN_chain` on `K` is `(viewN tape K C m).1 ++ (stepP tape K m).1`. Before: two descriptions with no stated relation (the chain's accumulated log `y.2 ++ m.1 ++ l.1` and the canonical view of round 194). After: equal, by induction on the campaign and the stage count.

`AspisRR205Ref.lean` (item (a)):
- `eval_agree` (Ref:34): a program on two oracles that agree on every address read by the first evaluation has the same evaluation.
- `chain_ref` (Ref:70): for `GoodTape n (tapeOf tau)`, injective salts and `not TouchLab C tau H m lb`, `PRE C (tapeOf tau) m` (the `chainPre` above at the start state of `genN_chain`) has the same evaluation on `Kl tau H lb` as on `Kl tau H (update lb m c)` for every block `c`.
- `chain_ref_log` (Ref:86): on the same hypotheses the chain log before the tree of stage `m + 1` is `(viewRef C tau H m lb).1 ++ (stepP (tapeOf tau) (Kl tau H (update lb m 0)) m).1`: the cache of the chain at that point (`cacheWrites` of this log) is round 198's reference view followed by the sampler segment. The sampler entries are at derivation addresses or the empty address (`sampler_off`, Ref:46), never at a leaf address.

`AspisRR205Lift.lean` (item (c)):
- `fscore tau labels v` (Lift:46): the mean over independent samples of the tree cells of call `j` (at the address function `addrY` of the last stage state of `v`, at the table `stagedTau tau labels`) of the indicator that the tree log is not `PartialFresh` at `cacheWrites v.1 (stagedTau tau labels)`. `SFail C tau labels H j` (Lift:54) is `fscore` at the evaluation of `PRE C (tapeOf tau) j` on the complete staged oracle `Kst tau labels H`.
- `stage_le_lazy` (Lift:66): the stage failure of round 204's `union_stage` (`lazyH .. 0 .. j .. (nfL ..)`, the chain with the freshness indicator, scored by the failure of the next tree) is at most `lazyMean (PRE C (tapeOf tau) j) (stagedTau tau labels) (fscore tau labels)`.
- `stage_lift` (Lift:81): if for every background oracle `H` the mean over `tau` (restricted to `GoodTape` and injective salts) of the mean over `labels` of `SFail` is at most `eps`, then the same mean of the round 204 stage failure is at most `eps`. The label average is taken outside the lazy chain and inside the complete-oracle quantity, where `chain_prefix_log` and `chain_ref` apply; the tree cells of the failing stage are the independent samples of `fscore`.

## Item 2 (first part): the structure of the complete-oracle stage failure

`AspisRR205Fail.lean`: `mem_log_keys` (Fail:31), `log_installed_value` (Fail:56), `cacheWrites_key` (Fail:73), `not_fresh_decomp` (Fail:87). For an installed table with no entry at a node address, a sample `s`, and the cache `cacheWrites vlog installed`: if the tree log is not `PartialFresh`, then (i) a node address of the tree is a key of `vlog`, or (ii) a non-installed leaf address of the tree is a key of `vlog`, or (iii) an address occurs twice in the tree log. The installed-value mismatch branch of round 201's `not_fresh_cases` does not occur.

`AspisRR205Lift.lean`: `NHe`, `LFe`, `ALe` (Lift:135 to 144) name the three events; `fail_le_events` (Lift:163) and `sfail_le_events` (Lift:180): `SFail C tau labels H j` is at most the mass of `NHe` over the tree cells, plus the indicator of `LFe`, plus the mass of `ALe` over the tree cells, with `vlog` the log of `PRE C (tapeOf tau) j` on `Kst tau labels H`.

What this establishes: items (a), (b), (c) of item 1, and the pointwise reduction of the stage failure to three events. What it does not: any bound on `NHe`, `LFe` or `ALe`.

## Not reached, and where the obstruction is

(2) `NHe`. `chain_prefix_log` splits `vlog` into the view before call `m` and the sampler segment; sampler keys have 138 bytes or none, node addresses 65, so only the view part can be a node address. The remaining steps are: the identification of the hidden-leaf entries of `stagedTau tau labels` at the leaf addresses of call `m` with `lv c p x = c (p - 2)` (positions `p >= 2`) and no entry at positions `0, 1`, for the family `inst c = stagedTau tau (labsOf (update lb m c))` that `nodeHit_partial` takes; `Uni` of `lv`; the application of `chain_ref` with `mean_split_coord` (round 193) at `V lb = update lb m 0`, so that `NHe` is a function of `(update lb m 0, lb m)` on the no-touch branch; and the call-`m` block salts of the chain's ready state (`readySpec`) as `(tau m).2` through `staged_call_block`. The per-call mass is then `Qv m * 262143 / 2^256` for the view part, plus the `TouchLab` mass of round 199.
(2) `LFe`: the non-installed leaf addresses are positions `0` and `1`. Round 195's `average_outside` is stated on the oracle `Ktau` (no hidden labels), while the chain's views are on `Kst`; round 199's guess lemmas (`coord_guess`, `touch_to_ref`) cover positions `p >= 2` only. A bound for positions `0, 1` on `Kst` needs the variant of that argument; it is not here.
(2) `ALe`: the chain-level alias is inside round 170's `Collision` by round 201's `alias_in_collision` and round 202's `cross_alias_in_collision`; the application at the sampled tree log of a stage is not made.
(3) The trees-first reorder of the fresh chain onto `kernel_XN`'s carrier, `terminal_N` and its plug: not started. The remaining premises of `RR_end_collision_partition_N_average_adv` are unchanged: `viewBudget`, `advBudget`, `inventory` (round 160's `FreshSaltInventory`), `terminal`, `0 <= eps_terminal`.
Next deliverable: the bound of `NHe` at the complete-oracle level with the budget premise, then `LFe` on `Kst`, then `ALe`, then `stage_lift` at each `j < n`.

## Charging table after round 205

Unchanged from round 204: `C(n,2)/2^256` (seed collision), `sum_m (Qv m + 262144 Qv m)/2^256` (derivation address or salt leaf read early), `Round159.collisionEps Q` (at `Q = QN n Q_H`), `sum_m (Qv m + 262142 Qv m)/2^256` (`TouchLab`), `sum_m Qv m * 262143/2^256` (`NodeHit`).

## Hypotheses of the new theorems

`chain_ref`, `chain_ref_log`: `GoodTape n (tapeOf tau)`, `Function.Injective (tauEquiv n tau).2`, and `not TouchLab C tau H m lb` (all three occur in the consumer's injective branch; the no-touch event is the complement of a charged event). `chain_prefix_log`, `chainSpec_fresh`, `preSpec_viewN`: `m < n`. `stage_lift`: the premise `hb`, the complete-oracle bound, which is the obligation of the charged events and is not discharged. `fail_le_events`, `not_fresh_decomp`: no entry of the installed table at a node address (satisfied by `Round203.staged_noParents`). `lazyG_pre`, `lazyH_le_lazyG`, `stage_le_lazy`, `chain_eval`, `eval_agree`, `sfail_le_events`: none beyond those shown.

## Receipts

`RR-LEAN-ROUND205-RECEIPTS.json` (search path in `RR-LEAN-ROUND205-LEAN-PATH.txt`). Accepted attempts, each exit 0, swap 0, cgroup caps MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0: `rr-r205-Pre-e1`, `rr-r205-Canon-e3`, `rr-r205-View-e1`, `rr-r205-Ref-e1`, `rr-r205-Fail-e1`, `rr-r205-Lift-e1`, and `rr-r205-dep201NodeHit-e1` (emit of round 201's unchanged `AspisRR201NodeHit`, which had no object). Replaced attempts (no result claimed): `Pre-a1` (exit 1, statement repaired), `Pre-a2` (check run of the accepted source), `Canon-e1` (exit 1: kernel excessive memory consumption in `histReply_eq`, stated over the concrete tree term; replaced by `histReply_gen`, stated for abstract tree and post views, so that no tree is unfolded), `Canon-e2` (exit 1, missing open), `View-a1` and `View-a3` (exit 1, tactic repairs), `View-a2` (exit 0 with a placeholder proof, no result claimed), `View-a4` (check run of the accepted source), `Ref-a1` (check run of the accepted source), `Fail-a1` (exit 1, missing dependency object), `Fail-a2` (exit 1), `Fail-a3` (check run of the accepted source), `Lift-a1`, `Lift-a2`, `Lift-a4`, `Lift-a5` (exit 1, repairs; a timeout at the decidability of `PartialFresh` on a concrete tree log was replaced by the propositional lemma `ind_le`), `Lift-a3` (exit 0 on an earlier version of the file), `Lift-a6` (check run of the accepted source). `#print axioms`: every theorem above, `[propext, Classical.choice, Quot.sound]` (`eval_agree` and `log_installed_value` use a subset).

## Obligation list after round 205

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls OPEN; the non-fresh chain reduced to `n` sampled stage failures DONE (round 204); the chain-to-view bridge DONE (`chain_prefix_log`, `chain_ref`, `chain_ref_log`, `stage_lift`); the stage failure reduced to three events DONE (`sfail_le_events`); open: the bounds of `NHe`, `LFe`, `ALe` and the application of `stage_lift` at each stage, the trees-first reorder onto `XN n tree`, `terminal_N` and its plug, then the mechanical restatements.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 203.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
