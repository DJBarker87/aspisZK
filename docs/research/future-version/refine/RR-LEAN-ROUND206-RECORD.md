Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment `genN` (round 196's `RR_end_collision_partition_N_average`, whose `terminal` premise is the mass of `Round170.chargedTerminal` at `N` calls, at most `threeTermN`).
Terminal-arm target: NOT proved. This round bounds the node-hit event (item 1) and the non-installed-leaf event (item 2) of the stage failure at the complete-oracle level, and composes the stage bounds into a bound of the non-fresh chain (item 4) in which the alias event `ALe` (item 3) is the one premise, `hAL`, not discharged. The trees-first reorder and `terminal_N` were not reached. The `terminal` premise stays a premise.

# Round 206

Five new modules in `lean/refine/` (`AspisRR206Addr`, `Node`, `Leaf`, `Stage`; the unchanged round 199 `AspisRR199Guard` was emitted so that its object exists). No earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries; the only restriction is the query-count budget premise of round 199's `touch_mass`. No counterexample was found. Status: target not yet established.

## Item 1: `NHe` on the complete staged oracle (proved)

`AspisRR206Addr.lean`
- `addr_ready` (Addr:152): for `GoodTape n (tapeOf tau)`, injective salts, any labels and background oracle, `m < n` and `p < KK`: the address function that `PRE C (tapeOf tau) m` computes from its last stage state is `LA ((tau m).2 p)` (`addrY ... p.val = LA ((tau m).2 p)`). Before: the leaf addresses of the tree of stage `m + 1` were an unidentified function of the chain state (round 205's open step). After: they depend on `tau` and `m` only. Proof: `readySpec_ready` (Addr:112), an induction on the campaign: the ready state's history has `m` replies and its table holds the derivation answers `K (deriveN tape m i)` (`fold_mem`, `hx_facts`, `eval_log_val`), and `Kst_derivation` gives `(tau m).2 i`.

`AspisRR206Node.lean`
- `nodeInputsP_len` (Node:41), `stepP_len` (Node:55), `NHm_append` (Node:86): a node address has 65 bytes, a sampler key 138 bytes or none, so the sampler segment never changes the node-hit mass `NHm a st vw` (Node:70, the mass over the tree cells of "an address of `vw` is a node address").
- `lookup_hidden` (Node:102), `lookup_none` (Node:112): `stagedTau tau labels (LA ((tau a).2 p))` is `some (labels (hiddenN n a p h))` for `p >= 2` and `none` for `p < 2` (injective salts).
- `nh_pointwise` (Node:202): for good tape and injective salts, `NHterm C tau H m (labsOf lb) <= [TouchLab C tau H m lb] + Gf C tau H m (update lb m Zb) (lb m)`, where `NHterm` (Node:183) is round 205's first summand of `sfail_le_events` (`NHterm_eq`, Node:189) and `Gf` (Node:175) is `NHm` at the leaf address function of the zeroed block, the table `stagedTau tau (labsOf (update lb0 m c))`, and the keys of `viewN (tapeOf tau) (Kl tau H lb0) C m`. Uses `chain_ref` and `chain_prefix_log` of round 205.
- `inner_bound` (Node:235): for fixed `lb0`, the mean of `Gf` over the block `c` of call `m` is at most `Q * 262143 / 2^256`, by round 201's `nodeHit_partial` with the family `inst c = stagedTau tau (labsOf (update lb0 m c))`, the leaf values `lvB c p x = c (p - 2)` (`2 <= p`) or `x`, `lvB_uni`, `perfect18_leaves` and `perfect18_internal`.
- `lb_bound` (Node:263): the label average of `Gf (update lb m Zb) (lb m)` is at most the same, by round 193's `mean_split_coord`.
- `nhe_mass` (Node:281): for `m : Fin n`, `Q`, and the budget premise `budget : forall H' t, (viewN t H' C m.val).1.length <= Q`:
  `mean_tau [GoodTape /\ Injective -> mean_labels NHterm C tau H m labels] <= (Q + Q*262142)/2^256 + Q*262143/2^256`, for every background oracle `H`. The first term is round 199's `touch_mass` (the `TouchLab` row), the second is `NodeHit` (round 200/201). Hypotheses: the budget premise; a decoder `D` (an argument of `touch_mass`, unused otherwise). This discharges `hb` for the `NHe` part.

## Item 2: `LFe` on `Kst` (proved, direct route)

`AspisRR206Leaf.lean`
- `lf_guess_salts` (Leaf:50), `lf_guess` (Leaf:118): for a view `W` of at most `Q` entries, the mass over a uniform coordinate `c` of "a key of `W` is `LA (c.2 p)` with `p < 2`" is at most `2 Q / 2^256`.
- `lf_pointwise` (Leaf:160): for good tape and injective salts, `LFterm C tau H m (labsOf lb)` (Leaf:151, round 205's second summand) is at most `Gc (viewN (tapeOf tau) (Kl tau H lb) C m) (tau m)` (Leaf:157): non-installed leaf positions are `0, 1` (`lookup_hidden`), their addresses are `LA ((tau m).2 p)` (`addr_ready`), and sampler keys have 138 bytes or none (`stepP_len2`).
- `lf_mass` (Leaf:200): `mean_tau [GoodTape /\ Injective -> mean_labels LFterm C tau H m labels] <= (Q + Q*262142)/2^256 + 2Q/2^256`, for every `H`, under the same budget premise. The first term is `hit_mass` of round 199 (the mass of `Hit`, which contains `TouchLab`); the route is `fresh_coord` (the view before call `m` is the reference view `Wst` off `Hit`, and the coordinate `tau m` is uniform and independent of it) followed by `lf_guess`. It is the oracle-change lemma of the brief in the form of round 199's reference view.
- Overlap: the term `(Q + Q*262142)/2^256` has the value of the `TouchLab` row and is a second occurrence of that expression (once through `NHe`, once through `LFe`); the term `2Q/2^256` (positions 0 and 1 of the salt vector against the keys of the view) is new and overlaps no earlier row.

## Item 3: `ALe` (not discharged)

`ALterm` (Stage:48) is the mass over the tree cells of "an address occurs twice in the tree log". Round 201's `alias_in_collision` and round 202's `cross_alias_in_collision` concern the tree log of the complete run `run K (genN ..)` and conclude `Round56.Collision` of that run. `ALterm` is a different object: the tree cells are the independent samples of `fscore` (the bound of `stage_lift` is for every fixed background oracle `H`, and `Collision` at `K = Kst tau labels H` depends on `H`, which is arbitrary there). The inclusion therefore does not apply to `ALterm` as stated, and no statement of the form `ALe -> Collision` at the complete-oracle level was built. The event is a coincidence of two vertex values of the sampled tree (the right children of two nodes with equal addresses); its mass is a birthday term over the cells of one tree and is not among the rows of the charging table. It is carried as the premise `hAL` of `stage_bound`, `stage_lazy_bound` and `nonfresh_chain_mass`.

## Item 4: the stage failure and the non-fresh chain (proved, with `hAL`)

`AspisRR206Stage.lean`
- `sfail_le_terms` (Stage:56): `SFail C tau labels H m <= NHterm + LFterm + ALterm`.
- `stage_bound` (Stage:62): with the budget premise `Q` and `hAL : mean_tau [GoodTape /\ Injective -> mean_labels ALterm] <= epsAL`: the `SFail` average at stage `m` is at most `((Q + Q*262142)/2^256 + Q*262143/2^256) + ((Q + Q*262142)/2^256 + 2Q/2^256) + epsAL`, which is `786431 Q / 2^256 + epsAL`.
- `stage_lazy_bound` (Stage:97): round 205's `stage_lift` applied with that bound for every `H`: the average of the lazy stage failure `lazyH .. 0 .. m .. nfL` is at most the same.
- `nonfresh_chain_mass` (Stage:116): for `Qv : Nat -> Nat` with `forall H' t m, m < n -> (viewN t H' C m).1.length <= Qv m` and `hAL` at every `m : Fin n`, the average of the non-fresh chain `lazyH .. 1 .. n .. (fun _ _ => 0)` of round 203's `staged_fb_le_split` is at most `sum_{j<n} [786431 * Qv j / 2^256 + epsAL j]` (each term written out in the statement). Uses round 204's `union_stage`.

What this establishes: the model-level bound of the non-fresh chain at the staged table, every term stated, with the alias premise. What it does not: the alias bound, the trees-first reorder onto `kernel_XN`, `terminal_N` and its plug, anything about the real program.

## Charging table after round 206

Unchanged rows of round 205: `C(n,2)/2^256` (seed collision), `sum_m (Qv m + 262144 Qv m)/2^256` (derivation address or salt leaf read early), `Round159.collisionEps Q` (at `Q = QN n Q_H`), `sum_m (Qv m + 262142 Qv m)/2^256` (`TouchLab`), `sum_m Qv m * 262143/2^256` (`NodeHit`). The non-fresh chain of this round uses the `TouchLab` expression twice per stage, `NodeHit` once, and adds `sum_m 2 Qv m / 2^256` (positions 0 and 1 against the view). The alias term `epsAL` is open.

## Hypotheses of the new theorems

`addr_ready`, `readySpec_ready`: `GoodTape`, injective salts, `m < n` (the campaign has a call `m`). `nh_pointwise`, `lf_pointwise`, `aOf_leaf`, `inner_bound`, `lb_bound`: `GoodTape n (tapeOf tau)` and injective salts (both occur in the consumer's injective branch). `nhe_mass`, `lf_mass`, `stage_bound`, `stage_lazy_bound`: the budget premise of `touch_mass` for call `m` (a query-count bound; nothing about what the adversary submits). `stage_bound`, `stage_lazy_bound`, `nonfresh_chain_mass`: `hAL`, the open alias obligation, stated as a bound on `ALterm`; it is satisfiable (the mass is at most 1) and does not contain the conclusion. All others: none beyond those shown.

## Receipts

`RR-LEAN-ROUND206-RECEIPTS.json` (search path in `RR-LEAN-ROUND206-LEAN-PATH.txt`). Accepted attempts, each exit 0, swap 0, cgroup caps MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0: `rr-r206-Addr-e1`, `rr-r206-Node-e1`, `rr-r206-Leaf-e1`, `rr-r206-Stage-e1`, and `rr-r206-dep199Guard-e1` (emit of round 199's unchanged `AspisRR199Guard`, which had no object). Replaced attempts (no result claimed): `Addr-a1` to `Addr-a3` (exit 1: maximum recursion depth and kernel memory in `readySpec_ready` from unfolding the sampler term `stepP`; replaced by `hx_facts` and `hx_after`, stated for an abstract sampler segment and call log, so that no sampler term is unfolded), `Addr-a4` (check run of the accepted source), `Node-a1` to `Node-a4` (exit 1, namespace and import repairs, `NHterm_eq` instance mismatch), `Node-a5` (check run of the accepted source), `Leaf-a1`, `Leaf-a2` (exit 1, missing import), `Leaf-a3` (check run of the accepted source), `Stage-a1` (check run of the accepted source). `#print axioms`: every theorem above, `[propext, Classical.choice, Quot.sound]` (`eval_log_val`, `fold_agr`, `nodeInputsP_len`, `stepP_len`, `stepP_len2` use a subset).

## Obligation list after round 206

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls OPEN; non-fresh chain bound DONE up to the alias premise (`nonfresh_chain_mass`); `NHe` and `LFe` bounded at the complete-oracle level DONE; open: the bound of `ALterm` (a birthday term over the cells of one tree), the trees-first reorder onto `XN n tree`, `terminal_N` and its plug, then the mechanical restatements.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 203.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
