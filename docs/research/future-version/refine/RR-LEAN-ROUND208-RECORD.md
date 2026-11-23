Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to `genN`.
Terminal-arm target: NOT proved. `FreshChainBound C D (threeTermN n W Q)` is not established, so `RR_end_N_of_fresh` (round 207) is not yet instantiated. This round delivers item 1 of the brief (root separation and the instance step onto the carrier of `kernel_XN`); items 2, 3 and 4 were not reached.

# Round 208

Two new modules in `lean/refine/`: `AspisRR208Root` and `AspisRR208Forest`. No earlier file is edited, no earlier theorem or premise is changed, nothing constrains what the adversary submits or queries. Round 207's `AspisRR207Terminal` (unchanged) was emitted so that its object exists. Status: target not yet established.

## Item 1: root coordinates of the `n`-tree carrier (proved)

`AspisRR208Root.lean`
- `carEquiv T n : Car T n ≃ (Fin n → FullTree T)` (Root:44 region), with `carEquiv_succ_zero` and `carEquiv_succ_succ` (stage 0 uses coordinate 0, the rest the shifted function); `mean_car_fun`: `mean (fun c : Car T n => f (carEquiv T n c)) = mean f`. This identifies round 207's carrier of the sampled chain with the tree component of round 197's `XN n tree`.
- `RChildren l r := FullTree l x FullTree r`, `rPack`, `rPackN`, `rootsEquiv n l r : (Fin n -> FullTree (.node l r)) ≃ (Fin n -> RChildren l r) x (Fin n -> State)`.
- `mean_roots`: `mean g = mean_{y : Fin n -> RChildren l r} mean_{rho : Fin n -> State} g (rPackN y rho)`.
- `mean_XN_roots`: the same on `XN n (.node l r)`: average over seeds, salts, labels and root-free children, then independently over the `n` roots.
- `gdN_rPackN`, `danger_rPackN`: the guard coordinates `gdN`, and with the label and seed coordinates every `abstractDanger` event, do not depend on the roots. The root of a tree is not an entry of `childListG` of that tree.
- `kernel_XN_fixed_roots`: for `tree = .node l r` with `internal = 262143`, every `good` that does not read the roots (hypothesis `goodRoot`, a property of the predicate supplied by the consumer, not a constraint on the adversary), every program `p`, base cache, decoders, and every root vector `rho0`: the average over seeds, salts, labels and root-free children of the first-bad indicator of `lazyMean (budgetReference Q W [] p) base`, with the roots frozen at `rho0`, is at most `threeTermN n W Q`. This is round 197's `kernel_XN` with the program allowed to be chosen after the roots, which is what the public phase of a reference campaign needs.

`AspisRR208Forest.lean`
- `chainF`: round 207's `chainD` indexed by `f : Fin k -> FullTree T`; `chainD_eq_chainF`.
- `sampH_forest`: `sampH .. k .. = mean_{f : Fin k -> FullTree T} chainF .. k f`, every table, value, program, address function, update, score, state and cache; no hypothesis. Composition of `trees_first_gen` (round 207) and `mean_car_fun`.
- `fresh_chain_forest`: the instance at the staged oracle of round 203's `staged_fb_le_split` (`midY`, `addrY`, `updY`, `finY (fbV labels D)`).
- `freshChainBound_of_forest`, `freshChainBound_of_roots`: `FreshChainBound C D eps` follows from the bound `eps` on the average over `(tau, labels, f)`, respectively over `(tau, labels, y, rho)` with `f = rPackN y rho`, of `chainF`. `TT = .node TTl TTr` is `rfl` (`TT_node`).

What this establishes: the instance step and the root separation that round 207 listed as not done (parts of its item (a)). What it does not establish: any bound on `chainF`; the relation between the first-bad score of the chain and the `abstractDanger` event of `kernel_XN`.

## Items 2, 3, 4: not reached

Where the work stops, with the first concrete obstruction found while reading:
- Item 2 (reference campaign). The chain state `YS = St x List (Bytes x State)` and `updY y m l = (updS m.2 l, y.2 ++ m.1 ++ l.1)` carry the full tree view `l` (log with child values and root) into the next stage (`St.after .. l`) and into the run log, so the reference must be a chain `chainF'` whose update keeps only the root and the public part of `l`, with `finY` replaced by the public continuation. The two-call construction is `publicProgram (rootsOf ..)` of rounds 182/186. For `n` calls the statement is: for each stage the real and reference stage programs have equal evaluation on every oracle that agrees off the danger inputs of that stage (the analogue of round 205's `eval_agree`, `chain_ref`). Not written.
- Item 3 (census). The decoders `seedDecode`, `guardDecode` of `kernel_XN` and the dictionary from the keys of `stagedTau tau labels` (derivation, leaf, node addresses) to coordinates of `XN` (`tauEquiv`, `hiddenN`, `saltListN`) are not written; round 191's `hidden_census` is the per-call count only.
- Item 4 (chain induction and final stage): needs items 2 and 3. `freshChainBound_of_roots` and `kernel_XN_fixed_roots` are the interface it plugs into: the induction should bound the integrand of `freshChainBound_of_roots` at each fixed `rho` by the first-bad mass of a reference run and then apply `kernel_XN_fixed_roots`.
- Per-tape counterexample to round 196's premise `terminal`: not compiled. It remains an argument (a campaign that fixes one seed vector); a faithful instance needs a concrete `genN` computation and is not a small finite instance. No counterexample to any requested statement was found.

## Hypotheses of the new theorems

`mean_car_fun`, `mean_roots`, `mean_XN_roots`, `gdN_rPackN`, `danger_rPackN`, `chainD_eq_chainF`, `sampH_forest`, `fresh_chain_forest`, `freshChainBound_of_forest` (premise: the stated bound), `freshChainBound_of_roots` (premise: the stated bound): none beyond the displayed bound. `kernel_XN_fixed_roots`: `internal (.node l r) = 262143` and `goodRoot` (the predicate `good` does not read the roots).

## Receipts

`RR-LEAN-ROUND208-RECEIPTS.json` (search path in `RR-LEAN-ROUND208-LEAN-PATH.txt`, same ordered list as round 207). Accepted attempts, each exit 0, swap 0, caps MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0: `rr-r208-Root-a3` (check) and `rr-r208-Root-e1` (emit), `rr-r208-Forest-a3` (check), `rr-r208-dep207Terminal-e1` (emit of the unchanged round 207 module so that its object exists). Replaced attempts (no result claimed): `Root-a1`, `Root-a2`, `Forest-a1`, `Forest-a2` (exit 1: a missing library name, an eta step, a case split). `#print axioms`: every new theorem `[propext, Classical.choice, Quot.sound]`.

## Obligation list after round 208

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls OPEN: non-fresh chain DONE (round 206); terminal averaged consumer and composition DONE conditional on `FreshChainBound` (round 207); generic trees-first, carrier identification and root separation DONE (rounds 207, 208); open: the reference campaign, the census, and the chain induction giving `FreshChainBound` at `eps = threeTermN n W Q`.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 203.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
