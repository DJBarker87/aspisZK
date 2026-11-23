Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment `genN` (round 196's `RR_end_collision_partition_N_average`, whose `terminal` premise is the mass of `Round170.chargedTerminal` at `N` calls, at most `threeTermN`).
Terminal-arm target: NOT proved. This round delivers item 1 (aliases connected to the global salt case split, cross-call aliases inside `Collision`) and the pointwise and unnormalized-mass terminal arm of item 2 (charged terminal implies a read supplying a hidden label, on the staged experiment). The comparison of the staged first-bad mass with the fresh chain and the charged events, the trees-first reorder, `terminal_N` and its plug were not reached. The `terminal` premise stays a premise.

# Round 202

Three new modules in `lean/refine/` (`AspisRR202Inject`, `AspisRR202Staged`, `AspisRR202Terminal`); no earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries. No counterexample was found. No new term enters the charging table. Status: target not yet established.

## Item 1: aliases and the global salt case split

`AspisRR202Inject.lean`:
- `SaltsInj n tape K` (Inject:36): `K` answers the `n * 2^18` derivation addresses of the tape with pairwise distinct values (round 199's `Function.Injective (tauEquiv n tau).2`, stated on an oracle).
- `call_facts` (Inject:40): for every call block of `cb tape K C` (any `K`, decoder `D`): the call index `v.history.replies.length` is below `n`, and the salt of the call at position `i < 2^18` is `K (deriveN tape m i)`.
- `call_salts_inj`: `SaltsInj n tape K` gives the per-call premise of round 201's `alias_in_collision` (salts injective on the leaves of `perfect 18 0`). `alias_in_collision_global`: round 201's theorem with `SaltsInj` in place of the per-call premise.
- `tree_reads_sub`: every address of a call's tree log is read by the run.
- `cross_values_ne`: two hash trees with leaf-address functions `LA`, `LB` of width 514, disjoint leaf addresses and clean inputs (equal answers imply equal inputs) have no common value. This is round 176's `values_injective` with two leaf functions.
- `cross_alias_in_collision`: for two call blocks with different call indices, `SaltsInj`, and the consumer's first-read budget, an address in both tree logs implies `Round56.Collision iv Q (run K (genN tape C D))`. Proof: absence of `Collision` gives clean inputs (`hashed_input_collision_included`); two nodes with the same address have equal values; `cross_values_ne` with leaf-address disjointness from `Round124.address_salt` and `SaltsInj`.

`AspisRR202Staged.lean`:
- `TreeAlias tape C K`: some call block has a repeated address in its tree log, or two calls with different indices read a common tree address.
- `treeAlias_in_collision`: `SaltsInj`, the first-read budget and `TreeAlias` imply `Collision`.
- `saltsInj_of_vals`: a vector `(tau a).2` injective as in `staged_split` and an oracle that answers it at the derivation addresses give `SaltsInj`.
- `treeAlias_Kst`: on `Kst tau labels H` in the injective branch of `staged_split` (hypotheses `GoodTape`, `Injective (tauEquiv n tau).2`, budget on that oracle), `TreeAlias` implies `Collision`.
- `treeAlias_Ktau`: on `Ktau H tau` with `GoodTape` and the budget, with NO injectivity premise: the non-injective branch is round 199's `salt_noninj_collision`, the injective branch is `treeAlias_in_collision`; both lie inside `Collision`.
- `staged_collision_le`: the injective-branch staged mean of the indicator of `Collision` is at most `mean_t [if GoodTape then mass (genN) Collision else 0]` (from `average_mass_staged`, nonnegativity of the other branch).

What this establishes: in-tree and cross-call aliases of the `2^18`-leaf trees of the `N` calls lie inside round 170's `Collision`, on both oracles of round 199's case split. They add no term to the charging table. What it does not: an alias between a tree address and an address read by the adversary before the call, or an address of the sampler segment, is `NodeHit`/`TouchLab` (rounds 199, 200, 201) and is not changed here. The budget premise (consumer's first-read budget at `Q`) is the one of round 199's `staged_split`, still open for `N` calls.

## Item 2 (terminal arm): staged first-bad

`AspisRR202Terminal.lean`:
- `terminalFirstBadN labels D z` : some read `(input, answer)` of `Round64.terminal D z` has `Round56.SuppliedLabel input (labels j)` for some `j`. (Round 174's `terminalFirstBad` is the same event with the two-call label vector; its iff-form is `terminal_first_bad_iff`.)
- `canon_agree`: every history at an honest call of the canonical blocks agrees with the oracle (`TableAgrees`), for every campaign, tape, oracle and history that agrees.
- `visible_of_call`: for a call block with the shape given by `Good`, a leaf of position `< 2` of the call is `Round56.Visible` (round 173's `joint_visible`).
- `charged_terminal_first_bad_N`: for every tape, campaign, decoder, oracle `K`, `iv`, `Q`, and labels with `K (LA (K (deriveN tape a p))) = labels (hiddenN n a p h)` for all `a`, `p >= 2`: `chargedTerminal D iv Q (run K (genN tape C D))` implies `terminalFirstBadN labels D (run K (genN tape C D))`. Proof: round 132's `preimage_terminal_window`, `saved_block` to place the saved leaf in a call block, `call_facts` for its salts; a leaf of position `< 2` is visible, hence known, contradicting the unseen label of the window; a leaf of position `>= 2` has the sampled label. No collision-freedom, injectivity or submitted-byte premise; the label hypothesis is satisfied on the staged oracle by round 198's `Kst_derivation` and `leaf_label_staged`.
- `charged_terminal_domination_N`: `mean_t [if GoodTape then mass (genN) (chargedTerminal D iv Q) else 0]` is at most the injective-branch staged mean `mean_tau [if GoodTape and Injective then mean_labels lazyMean (materialize genN) (stagedTau tau labels) [terminalFirstBadN labels D] else 0]`, under the budget premise of `staged_split`. The non-injective branch is zero: `salt_noninj_collision` puts it in `Collision`, which `chargedTerminal` excludes. This is the `N`-call form of round 174's `charged_terminal_domination`.

What this establishes: the unnormalized domination of the charged terminal mass by the staged first-bad mass for every number of calls. What it does not: the staged first-bad mass is the mass on the real run at the staged table; its comparison with the fresh chain (`chain_lawH` at the staged table with `Extends installed cur`, `noParents`, `lazyG_le_split`), the bounds of the non-fresh mass by `TouchLab`, `NodeHit`, the seed test and seed collision, the trees-first reorder onto `kernel_XN`'s carrier, `terminal_N` and its plug.

## Charging table after round 202

Unchanged from round 201: `C(n,2)/2^256` (seed collision), `sum_m (Qv m + 262144 Qv m)/2^256` (derivation address or salt leaf read early), `Round159.collisionEps Q` (covers the salt coincidence, duplicate honest reads, the in-tree alias branch and, by `treeAlias_in_collision`, cross-call aliases of tree addresses), `sum_m (Qv m + 262142 Qv m)/2^256` (`TouchLab`), `sum_m Qv m * 262143/2^256` (`NodeHit`). The N-call END bound with the terminal arm is not stated: `terminal` remains a premise of `RR_end_collision_partition_N_average`.

## Not reached

Item 2 remainder (first-bad domination against the fresh chain and the charged events), item 3 (trees-first reorder, `terminal_N`, plug). Next deliverable: instantiate `genN_chain` and `chain_lawH` at `stagedTau tau labels` (`Extends installed cur`, `noParents`) for the indicator `terminalFirstBadN`, split by `lazyG_le_split`, bound the non-fresh mass by `not_fresh_cases` with `nodeHit_partial`, `TouchLab` and `treeAlias_Kst`, and reorder the fresh chain's `Samples` onto the carrier of `kernel_XN` (`projS`, `mean_proj`).

## Hypotheses of the new theorems

`call_facts`: membership of the call block. `call_salts_inj`, `alias_in_collision_global`, `cross_alias_in_collision`, `treeAlias_in_collision`: `SaltsInj n tape K`, the consumer's first-read budget at `Q`. `treeAlias_Kst`: `GoodTape`, injectivity of `(tauEquiv n tau).2`, budget. `treeAlias_Ktau`: `GoodTape`, budget. `staged_collision_le`: none. `canon_agree`: agreement of the starting history. `charged_terminal_first_bad_N`: the label identity above. `charged_terminal_domination_N`: the budget premise of `staged_split`. None restricts the adversary.

## Receipts

`RR-LEAN-ROUND202-RECEIPTS.json` (search path in `RR-LEAN-ROUND202-LEAN-PATH.txt`). Accepted attempts: `rr-r202-Inject-a3` (emit, exit 0), `rr-r202-Staged-a2` (emit, exit 0), `rr-r202-Terminal-a1` (check, exit 0); each with swap 0 and cgroup caps MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Replaced attempts (no result claimed): `Inject-a1` (exit 1, missing dependency object), `Inject-a2` (exit 0 on a source that differed from the final one only in `#print axioms` lines), `Staged-a1` (exit 1). Dependency object of an earlier round's unchanged source emitted so that the new modules could import it: `rr-r202-dep201Alias-e1`. `#print axioms`: all theorems above, `[propext, Classical.choice, Quot.sound]`, except `agrees_foldl`, `[propext]`.

## Obligation list after round 202

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls OPEN; reduced: kernel and guard marginals (`kernel_XN`), interleaved phase law, two-stage pre-sampling, label freshness, `TouchLab`, salt-collision branch, node-answer freshness, `NodeHit`, `genN` as a chain, in-tree alias DONE (rounds 197 to 201); cross-call alias inside `Collision` (`cross_alias_in_collision`, `treeAlias_Ktau`, `treeAlias_Kst`) DONE; charged terminal implies staged first-bad (`charged_terminal_first_bad_N`, `charged_terminal_domination_N`) DONE; open: instantiation of the chain at the staged table for `terminalFirstBadN` with the bound of the non-fresh mass, the trees-first reorder onto `XN n tree`, `terminal_N` and its plug, then the mechanical restatements.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 196; the `terminal` premise of `RR_end_collision_partition_N_average` OPEN; FreshKS at `N * 786,507 + Q_H` OPEN; the first-read budget premise of `staged_split` for `N` calls OPEN.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
