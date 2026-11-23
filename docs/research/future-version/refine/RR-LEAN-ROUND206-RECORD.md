Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment `genN` (round 196's `RR_end_collision_partition_N_average`, whose `terminal` premise is the mass of `Round170.chargedTerminal` at `N` calls, at most `threeTermN`).
Terminal-arm target: NOT proved. This round bounds the three events of the stage failure (`NHe`, `LFe`, `ALe`) at the complete-oracle level and composes them into a bound of the non-fresh chain with every term stated (`nonfresh_chain_total`, no open premise). The trees-first reorder and `terminal_N` were not reached. The `terminal` premise stays a premise.

# Round 206

Nine modules in `lean/refine/` (`AspisRR206Addr`, `Node`, `Leaf`, `Stage`, `AliasP`, `AliasL`, `AliasG`, `Chain`; the unchanged round 199 `AspisRR199Guard` was emitted so that its object exists). No earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries; the only restriction is the query-count budget premise of round 199's `touch_mass`. No counterexample was found. Status: target not yet established.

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

## Item 3: `ALe` (proved; a new birthday term, not an inclusion in `Collision`)

Round 201's `alias_in_collision` and round 202's `cross_alias_in_collision` concern the tree log of the complete run `run K (genN ..)` and conclude `Round56.Collision` of that run. `ALterm` (Stage:48), the third summand of `sfail_le_events`, is a different object: its tree cells are the independent samples of `fscore`, and the bound of `stage_lift` is for every fixed background oracle `H`, while `Collision` at `K = Kst tau labels H` depends on `H`. The inclusion does not apply to `ALterm` as stated and was not used. The event is bounded directly:

`AspisRR206AliasP.lean` (probability, generic in the installed table and the tree)
- `vn` (AliasP:72), `vi` (AliasP:76), `fc`, `ic`: the values of the non-installed vertices of a sampled tree (non-installed leaves and internal nodes, each an independent uniform cell), the installed leaf values (fixed), and their numbers.
- `A_F` (AliasP:254): for a fixed list `W`, the mass that a non-installed vertex value lies in `W` is at most `fc * |W| / 2^256`.
- `bad_mass` (AliasP:310): the mass of `Bad` (two non-installed vertex values coincide, or one equals an installed leaf value) is at most `(fc (fc - 1) / 2 + fc * ic) / 2^256`. By induction on the tree with the independence of the left, right and own cells (`mean_pair_le`, `mean_own_le`); the recursion adds exactly the pairs `fc_l fc_r + fc_l ic_r + fc_r ic_l + fc_l + fc_r + ic_l + ic_r`.

`AspisRR206AliasL.lean` (structure)
- `keys_cases` (AliasL:85), `dup_vall` (AliasL:104), `alias_bad` (AliasL:193): for a tree whose leaves are distinct, with leaf addresses injective on the leaves and not of 65 bytes, an address occurring twice in the tree log (`ALe`) implies that the installed leaf values are not distinct or `Bad` holds: a repeated node address forces equal right-child values at two distinct vertices (`nodeAddress_snd_inj`, `vall_perm`).

`AspisRR206AliasG.lean` (the instance)
- `alias_facts` (AliasG:73): for the chain's leaf address function (`addr_ready`), the leaves of `TT` are distinct, the addresses injective (injective salts) and of 514 bytes, at most 2 leaves are non-installed (`lookup_none`) and at most 262142 are installed (`lookup_hidden`).
- `vi_nodup` (AliasG:125): if the block `lb m` of hidden labels is injective, the installed leaf values are distinct.
- `alias_pointwise` (AliasG:165): `ALterm C tau H m (labsOf lb) <= [lb m not injective] + Pal / 2^256`, `Pal = 262145 * 262144 / 2 + 262145 * 262142 = 103079084030`.
- `alias_mass` (AliasG:209): `mean_tau [GoodTape /\ Injective -> mean_labels ALterm C tau H m labels] <= duplicateEps 262142 + Pal / 2^256`, for every `H`, where `duplicateEps 262142 = C(262142, 2) / 2^256` (round 166's `noninjective_salt_bound` through the uniform coordinate `lb m`). `C(262142, 2) + Pal = 137438167041`, below `2^37`.

## Item 4: the stage failure and the non-fresh chain (proved)

`AspisRR206Stage.lean`
- `sfail_le_terms` (Stage:56): `SFail C tau labels H m <= NHterm + LFterm + ALterm`.
- `stage_bound` (Stage:62): with the budget premise and a bound `epsAL` of the `ALterm` average, the `SFail` average at stage `m` is at most `((Q + Q*262142)/2^256 + Q*262143/2^256) + ((Q + Q*262142)/2^256 + 2Q/2^256) + epsAL`.
- `stage_lazy_bound` (Stage:97): round 205's `stage_lift` applied with that bound for every `H`: the average of the lazy stage failure `lazyH .. 0 .. m .. nfL` is at most the same.
- `nonfresh_chain_mass` (Stage:116): the same summed over the stages through round 204's `union_stage`, with `epsAL` a parameter.

`AspisRR206Chain.lean`
- `nonfresh_chain_total` (Chain:29): for `Qv : Nat -> Nat` with `forall H' t m, m < n -> (viewN t H' C m).1.length <= Qv m`, the average over the tape-and-salt coordinates (good tape, injective salts) and the labels of the non-fresh chain `lazyH TT (stagedTau tau labels) 1 .. n .. (fun _ _ => 0)` of round 203's `staged_fb_le_split` is at most
  `sum_{j<n} [ ((Qv j + Qv j 262142)/2^256 + Qv j 262143/2^256) + ((Qv j + Qv j 262142)/2^256 + 2 Qv j/2^256) + (C(262142,2)/2^256 + Pal/2^256) ]`,
  that is `sum_{j<n} [786431 Qv j + 137438167041] / 2^256`. This is `nonfresh_chain_mass` with `epsAL j` the bound of `alias_mass`; no premise beyond the budget.

What this establishes: the model-level bound of the non-fresh chain at the staged table, every term stated. What it does not: the trees-first reorder onto `kernel_XN`, `terminal_N` and its plug, the plug into `RR_end_collision_partition_N_average_adv`, anything about the real program, any bit figure.

## Charging table after round 206

Unchanged rows of round 205: `C(n,2)/2^256` (seed collision), `sum_m (Qv m + 262144 Qv m)/2^256` (derivation address or salt leaf read early), `Round159.collisionEps Q` (at `Q = QN n Q_H`), `sum_m (Qv m + 262142 Qv m)/2^256` (`TouchLab`), `sum_m Qv m * 262143/2^256` (`NodeHit`). The non-fresh chain of this round carries the `TouchLab` expression twice per stage (through `NHe` and through `LFe`), `NodeHit` once per stage, and adds two new rows: `sum_m 2 Qv m / 2^256` (positions 0 and 1 against the view) and `n * 137438167041 / 2^256` (`n (C(262142,2) + Pal)`: the birthday term of the vertex values of one sampled tree and the coincidence of the hidden labels of one call, per stage). These rows overlap no earlier row; in particular the alias term is not part of `collisionEps`.

## Hypotheses of the new theorems

`addr_ready`, `readySpec_ready`: `GoodTape`, injective salts, `m < n`. `nh_pointwise`, `lf_pointwise`, `aOf_leaf`, `inner_bound`, `lb_bound`, `alias_facts`, `vi_nodup`, `alias_pointwise`: `GoodTape n (tapeOf tau)` and injective salts (both occur in the consumer's injective branch). `nhe_mass`, `lf_mass`, `stage_bound`, `stage_lazy_bound`, `nonfresh_chain_mass`, `nonfresh_chain_total`: the budget premise of `touch_mass` for call `m` (a query-count bound; nothing about what the adversary submits). `nonfresh_chain_mass`, `stage_bound`, `stage_lazy_bound`: a bound `epsAL` of the alias average (discharged in `nonfresh_chain_total`). `alias_bad`, `dup_vall`, `keys_cases`: distinct leaves, injective leaf addresses, leaf addresses not of 65 bytes (satisfied by `alias_facts`). `bad_mass`, `A_F`: none. All others: none beyond those shown. The decoder `D` appears as an unused argument where `touch_mass`, `hit_mass` or `fresh_coord` take it.

## Receipts

`RR-LEAN-ROUND206-RECEIPTS.json` (search path in `RR-LEAN-ROUND206-LEAN-PATH.txt`). Accepted attempts, each exit 0, swap 0, cgroup caps MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0: `rr-r206-Addr-e1`, `rr-r206-Node-e1`, `rr-r206-Leaf-e1`, `rr-r206-Stage-e1`, `rr-r206-AliasP-e1`, `rr-r206-AliasL-e1`, `rr-r206-AliasG-e1`, `rr-r206-Chain-e1`, and `rr-r206-dep199Guard-e1` (emit of round 199's unchanged `AspisRR199Guard`, which had no object). Replaced attempts (no result claimed): `Addr-a1` to `Addr-a3` (exit 1: maximum recursion depth and kernel memory in `readySpec_ready` from unfolding the sampler term `stepP`; replaced by `hx_facts` and `hx_after`, stated for an abstract sampler segment and call log, so that no sampler term is unfolded), `Addr-a4` (check run of the accepted source), `Node-a1` to `Node-a4` (exit 1, namespace and import repairs, `NHterm_eq` instance mismatch), `Node-a5` (check run of the accepted source), `Leaf-a1`, `Leaf-a2` (exit 1, missing import), `Leaf-a3` (check run of the accepted source), `Stage-a1` (check run of the accepted source), `AliasP-a1` to `AliasP-a10` (exit 1, dependent-type and decidability-instance repairs; a timeout in `isDefEq` from unifying `if` instances was replaced by instance-generic indicator lemmas), `AliasP-a11` (check run of the accepted source), `AliasL-a1` (exit 1), `AliasL-a2` (exit 0 on an earlier version without `alias_bad`), `AliasL-a3` (check run of the accepted source), `AliasG-a1` (exit 1), `AliasG-a3` (exit 1, a timeout in `nlinarith` on the large terms, replaced by the abstract lemma `P_mono`), `AliasG-a2`, `AliasG-a4` (check runs; `a2` on an earlier version), `Chain-a1` (check run of the accepted source). `#print axioms`: every theorem above, `[propext, Classical.choice, Quot.sound]` (`eval_log_val`, `fold_agr`, `nodeInputsP_len`, `stepP_len`, `stepP_len2`, `nodeAddress_snd_inj`, `keys_cases`, `dup_vall`, `vi_eq`, `fc_eq`, `ic_eq` use a subset).

## Obligation list after round 206

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls OPEN; non-fresh chain bound DONE (`nonfresh_chain_total`); `NHe`, `LFe`, `ALe` bounded DONE; open: the trees-first reorder onto `XN n tree`, `terminal_N` and its plug, then the mechanical restatements.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 203.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
