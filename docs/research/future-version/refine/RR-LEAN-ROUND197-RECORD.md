Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment `genN` (round 196's `RR_end_collision_partition_N_average` over the round 196 fixture).
Terminal-arm target (the `terminal` hypothesis of that consumer, the mass of `Round170.chargedTerminal` at `N` calls, at most `threeTermN`): NOT proved. This round delivers the scope (item 1) and the first generalized piece of the chain, the guard marginals and the three-term estimate on a carrier of `n` trees (`kernel_XN`). The mass bound `terminal_N` and its plug into the consumer (items 2 and 3) are not proved.

# Round 197

One new module, `lean/refine/AspisRR197Kernel.lean`; no earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries. Status: target not yet established.

## Item 1: scope of the chain from `chargedTerminal` to the kernel (record only)

The chain is the 28 modules of rounds 173, 174, 180 and 186 (259 declarations, about 4,100 lines). Two facts decide the scope.

(a) The statements are not only fixed to `Fin 2`. They are written over round 168's fixture: `Round168.Fixed.campaign`, `Fixed.historyFor`, `Fixed.salts`, `Round168.campaign coins f D` with its coin set `Fin coinCount`, and a program of the shape "two honest calls, then the continuation" (`Round174.twoCallProgram`, `honestPair`). The N-call experiment of round 196 is `genN` over a different fixture (`deriveN`, `saltsN`, `sampleN`, `callCodeN`, `baseN`), and its run interleaves adversary reads with the honest calls (`CampN`, `canonBlocks`, `viewN`). So replacing `Fin 2` by `Fin n` is not enough for a declaration whose statement names the two-call run.

(b) The pre-sampling differs. Rounds 174 and 180 pre-sample salts and hidden labels with `stagedTable`/`Round102.install` on round 168's coins; round 195 pre-samples the derivation addresses with `Ktau` on `Fin n -> Coord`. The label coordinates are still pre-sampled at leaf addresses, which depend on the salts.

Classification (by a text scan of each declaration's statement and proof for the two-call constants and fixture names, then by hand for the module roles; counts are of declarations, including definitions):

- REUSE, no change (statement and proof mention neither `Fin 2`, the two-tree constants nor round 168 names): 97. Examples: `MP`, `Uni`, `FullTree`, `projS`, `mean_proj`, `rootG`, `childListG`, `child_listG_length`, `root_proj`, `child_proj` (round 186); `interleaved_kernel`, `view_reference_fresh_target` (round 186); `lazy_bind`, `captured_bind`, `collect_eval` (round 180); `saltGuards`, `childGuards`, `guard_partition` (round 174); `joint_visible`, `known_members`, `known_cut_core`.
- MECHANICAL, same argument restated with `Fin n`, `Bc n`, `Sc n`, `Gc n` or over the round 196 fixture instead of `Round168.Fixed`: 102. Examples: `hiddenCoord`/`hiddenIndex`/`hiddenAddress` (index arithmetic `a * 262142 + (p - 2)`), `eligible_exact`/`eligible_count`/`campaign_B`/`campaign_S` (census), `leafVal`, `uni_rootG`, `child_pos_uniform`, `guards_pos_uniform`, `kernel_X`, `uni_seed`, `uni_saltList`, `staged_leaf_get`, `sampler_not_guarded` (round 192's `sampler_entries_narrow` and `leaf_not_sampler_entry` already carry the width argument), `fixed_leaf_frame` and the other frame lemmas of round 180, `terminal_first_bad_iff`. Five of these are re-done in this round (below).
- NEW ARGUMENT: 60. These are the declarations whose proofs use that the run is "honest pair, then continuation": `campaign_call_phases`, `callAt`/`leafAt` (defined by cases on `a : Fin 2` through `historyFor`; the N-call history is a recursion on the campaign), `campaign_known_cut`, `terminal_eligible_window` (round 173); all of `Round174.Continuation` and `Round174.Phases` (`two_call_phase_law`, `campaign_phase_law`, `continuation_phase_law`, `charged_terminal_law`) and `charged_terminal_first_bad`, `charged_terminal_domination`; `blocksProgram`, `blocks_indicator_law`, `clean_blocks_fresh`, `clean_phase_join`, `clean_original_product`, `clean_average_product`, `terminal_product_domination` and the `end_*`/`captured_*` suffix lemmas (round 180); `trees_first`, `sampleView`, `honest_score_eq`, `target_eq_MF`, `trees_first_cached`, `terminal_mass_bound`, `average_END_terminal_substituted` (round 186). What changes: an adversary read may precede a later honest call, so the cache seen by call `a`'s tree reads includes earlier adversary reads, and the continuation is a recursion on `CampN` rather than a function of two replies. Needed: (i) the phase law as a recursion on `CampN` using round 194's `canonBlocks`/`canon_view_agrees` in place of `historyFor`; (ii) freshness of call `a`'s salted tree inputs relative to the adversary reads before it (a salt-guess event of round 195's arm B type, over the tree addresses rather than the derivation addresses); (iii) the trees-first reorder and the staged label pre-sampling for the `n`-call product, with `Round170.campaign_noninjective_salt_paid` for the non-injective salt branch at `n * 262144` salts.

Generalization was done by import and restatement; no declaration is cloned wholesale. Nothing in the scope contradicts the target: no counterexample was found, and none of the new-argument items was attempted beyond naming it.

## Item 2 (first piece): `kernel_XN` (proved)

`AspisRR197Kernel.lean`. Carrier `XN n tree := (Fin n -> State) x ((Fin n x Fin 262144 -> State) x ((Fin (Bc n) -> State) x (Fin n -> FullTree tree)))`: `n` seeds, `n * 262144` salts, `Bc n = n * 262142` hidden labels, one non-dependent tree sample per call. `gdN tree x g` is entry `g % 524287` of the guard list of call `g / 524287`, that list being the call's salts followed by the child values of its tree (`guardsCall`, length 524,287: `guardsCall_length`, premise `internal tree = 262143`); `Gc n = n * 524287` guards.

- `mp_coord` (Kernel:34): a coordinate of a function space `I -> A` is measure preserving, for any finite nonempty `A`.
- `leaf_uni` (Kernel:58): the value of leaf `p` of call `a` (`leafValN`: label `hiddenN n a p` for `2 <= p < 262144`, the free sample otherwise) is a uniform coordinate of (labels, free sample).
- `uni_rootG_gen`, `child_pos_uniform_gen` (Kernel:74, 85): round 186's `uni_rootG` and `child_pos_uniform` for an arbitrary label carrier `L` and leaf-value function `lv : L -> Nat -> State -> State` whose leaf values are uniform coordinates (premise `hl`, discharged by `leaf_uni`).
- `seed_uni`, `lab_uni`, `gd_uni` (Kernel:160, 169, 183): every seed, every hidden label and every guard of `XN n tree` is a uniform coordinate, for every `n`, with `internal tree = 262143` for the guards.
- `kernel_XN` (Kernel:227): for every `n`, `tree` with `internal tree = 262143`, predicate `good`, `W`, `Q`, decoders `seedDecode : Fin n -> Bytes -> Bytes`, `guardDecode : Fin (Gc n) -> Bytes -> Bytes`, program `p` and base cache,
  `mean_x lazyMean (Round182.budgetReference Q W [] p) base (fun z => if good x /\ exists input answer, (input, answer) in z.1 /\ abstractDanger (B := Bc n) (S := n) (G := Gc n) (labels) (seeds) (gdN tree) seedDecode guardDecode x input then 1 else 0) <= threeTermN n W Q`.
  This is round 186's `kernel_X` (two trees, `threeTerm W Q`) for `n` trees, stated in the `abstractDanger` form. At `n = 2` the bound is `threeTermN 2 W Q = threeTerm W Q` (`threeTermN_two`).

What this establishes: the tree-derived guard marginals of the N-tree carrier, which round 191 recorded as not proved, and the abstract first-bad estimate on it. What it does not establish: any connection of `XN` to the experiment `genN` or to `Round170.chargedTerminal`; the equivalence of `abstractDanger` with the list-membership danger of round 186 (`danger_x_iff`) for `n` trees; the window budget `W` for the N-call campaign. `good` and both decoders are arbitrary (the estimate does not use them).

Hypotheses: `internal tree = 262143` (the tree is the perfect tree of height 18; used only for the guard family); nothing else.

## Item 3 and the terminal-arm mass (NOT proved; where this round stopped)

`terminal_N` was not stated for `genN`. The first missing step, in the order the scope gives, is the phase law for the interleaved run (new-argument class (i) above) together with the pre-sampling of the hidden labels for `n` calls; everything below it in the chain (kernel, guard marginals, `terminal_three_term_N`) is now generic in `n`. The `terminal` premise of `RR_end_collision_partition_N_average` therefore stays a premise.

## Receipts

`AspisRR197Kernel` is compiled and emitted in the X20 environment of record; receipts are in `RR-LEAN-ROUND197-RECEIPTS.json` (search path in `RR-LEAN-ROUND197-LEAN-PATH.txt`). Attempt `rr-r197-Kernel-a2`: exit 0, wall 0:02.15, peak RSS 4,641,932 KiB, swap 0, cgroup caps MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. `#print axioms` for `mp_coord`, `leaf_uni`, `child_pos_uniform_gen`, `guardsCall_length`, `gd_uni`, `kernel_XN`: `[propext, Classical.choice, Quot.sound]` each. Attempt `rr-r197-Kernel-a1` (earlier source, exit 1: an omega step in `hiddenN`, a redundant tactic, an argument order in `kernel_XN`) was replaced by a changed source; no result is claimed from it. Imports are earlier rounds' emitted objects (rounds 183, 186, 191), reused, not recompiled.

## Obligation list after round 197

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls OPEN; reduced: kernel and guard marginals for `n` trees DONE (`kernel_XN`); open are the 60 new-argument declarations of item 1 (interleaved phase law, tree-input freshness against earlier adversary reads, trees-first reorder and label pre-sampling for `n` calls), then the 102 mechanical restatements.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 196; the `terminal` premise of `RR_end_collision_partition_N_average` OPEN; FreshKS at `N * 786,507 + Q_H` OPEN.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
