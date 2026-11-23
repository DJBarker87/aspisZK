Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to `genN` (round 196's `RR_end_collision_partition_N_average`).
Terminal-arm target: NOT proved. The terminal arm is reduced, with no further gap, to one named statement `FreshChainBound` (the sampled fresh chain's first-bad mass); the trees-first reorder is proved in its generic form only. `FreshChainBound` is not proved and is a hypothesis only of the two conditional theorems below.

# Round 207

Four modules in `lean/refine/`: `AspisRR207Reorder`, `AspisRR207Plug`, `AspisRR207Terminal` (new), and round 203's unchanged `AspisRR203Discharge` (emitted so that its object exists). No earlier file is edited, no earlier theorem or premise is changed, nothing constrains what the adversary submits or queries. Status: target not yet established.

## Item 1: the trees-first reorder (generic form proved, instance not reached)

`AspisRR207Reorder.lean`
- `Car T k`, `chainD` (Reorder:41): the carrier of `k` trees (one `FullTree T` of round 186 per stage) and the chain in which stage `j` uses the `j`-th tree through `projS (addr y m.2) installed T`, with the lazy law of the stage program as the only remaining average.
- `trees_first_gen` (Reorder:67): for every `T`, table `installed`, value `bad`, program `mid`, address function, update, final score, state and cache: `sampH T installed bad mid addr upd k y cur fin = mean_{c : Car T k} chainD .. k c y cur`. Uses `mean_proj` (round 186) per tree and `lazyMean_mean` to move the tree averages outside. No hypothesis. Applied at the instance of round 203's `staged_fb_le_split` it rewrites `FreshChainBound` on the carrier of `n` full trees; this instance step and the relation of that carrier to `kernel_XN`'s `XN n tree` (equivalence `tauEquiv n`, `Fin (n*KK)` against `Fin n x Fin KL`, `Car` against `Fin n -> FullTree`) were not done.

## Item 2: the terminal arm (composed; fresh-chain term open)

Finding on the interface. Round 196's `RR_end_collision_partition_N_average` (and round 203's `_adv` form) take `terminal : forall t injective, mass_t(chargedTerminal) <= eps_terminal` with one number `eps_terminal`. A bound on the average over `t` does not give that premise: the consumer is applied tape by tape. A campaign that fixes one seed vector has mass at that tape not controlled by the average. This was not compiled as a counterexample (argument only). The corrected form follows the two-call pattern of round 186 (`round186_END` with `eps := mass_t`, averaged afterwards).

`AspisRR207Plug.lean`
- `RR_end_collision_partition_N_average_term` (Plug:42): round 196's averaged END bound with `terminal` and `eps_terminal` replaced by the term `mean_t [t injective] mass_t(chargedTerminal D iv Q)`. Same premises otherwise (`viewBudget`, `honest`, `budget`, `advBudget`, `inventory`). Proof: the per-tape consumer at `eps_terminal := mass_t`, then the mean, as in round 196.

`AspisRR207Terminal.lean`
- `FreshChainBound C D eps` (Terminal:41): `mean_tau [GoodTape /\ injective salts] mean_labels sampH TT (stagedTau tau labels) 0 .. n .. (finY .. (fbV labels D)) <= eps`.
- `terminal_average_N` (Terminal:52): for `AdvBudgetN C Q_H`, the budget premise of `nonfresh_chain_total`, and `FreshChainBound C D eps`: `mean_t [t injective] mass_t(chargedTerminal D iv (QN n Q_H)) <= eps + sum_{j<n} [ ((Qv j + Qv j 262142)/2^256 + Qv j 262143/2^256) + ((Qv j + Qv j 262142)/2^256 + 2 Qv j/2^256) + (duplicateEps 262142 + Pal/2^256) ]`. Uses `charged_terminal_domination_N_adv` (round 203), `staged_fb_le_split` (round 203), `nonfresh_chain_total` (round 206).
- `RR_end_N_of_fresh` (Terminal:111): the END bound of `RR_end_collision_partition_N_average_term` at `Q = QN n Q_H`, with the terminal term replaced by the right side of `terminal_average_N`.

## Item 3: the N-call END bound and what remains

`RR_end_N_of_fresh`: `mean_t weakMass <= mean_t [injective] FreshKS-score + (Q_H + QSc n + 1111) * C(264,22)/C(262144,22) + (eps + nonfresh sum) + collisionEps(QN n Q_H) + sum_{m<n} (Qv m + KK Qv m)/2^256 + C(n,2)/2^256`, where `nonfresh sum` is the sum displayed above (`sum_j [786431 Qv j + 137438167041]/2^256`). Remaining premises and open terms: `FreshChainBound C D eps` (to be taken at `eps = threeTermN n W Q`, with the window and query budgets that make the real run at most the capped reference); `viewBudget` and `advBudget` (query-count budgets); the fresh-salt inventory; the mean FreshKS score (to be bounded at the N-call trace length). Obligation 15 (real per-attempt derivation) is untouched.

Where the proof of `FreshChainBound` stops: after `trees_first_gen`, the chain with given trees must be compared with a reference that does not depend on the carrier, as rounds 182 to 186 do for two calls. For `n` calls interleaved with adversary reads this needs (a) the carrier of `n` trees with the root coordinates separated from the guard coordinates, (b) a reference campaign in which each honest call is replaced by its public phase at the root, with the stage-wise statement that the real and reference runs agree until the first read of a danger input, (c) that every key of the staged table and of the tree logs is a danger input, (d) the chain-level induction and the final stage (`witnessFreeGame` and the verifier) against the first-bad score. None of (a) to (d) is compiled.

## Hypotheses of the new theorems

`trees_first_gen`: none. `RR_end_collision_partition_N_average_term`: `viewBudget`, `honest`, `budget`, `advBudget`, `inventory` (round 196's, unchanged). `terminal_average_N`, `RR_end_N_of_fresh`: `AdvBudgetN C Q_H`, the query budget `viewBudget` (and `inventory` for the latter), and `FreshChainBound C D eps`.

## Receipts

`RR-LEAN-ROUND207-RECEIPTS.json` (search path in `RR-LEAN-ROUND207-LEAN-PATH.txt`). Accepted attempts, each exit 0, swap 0, caps MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0: `rr-r207-Reorder-a2` (check) and `rr-r207-Reorder-e1` (emit), `rr-r207-Plug-a4` (check) and `rr-r207-Plug-e1` (emit), `rr-r207-Terminal-a2` (check), `rr-r207-dep203Discharge-e1` (emit of the unchanged round 203 module). Replaced attempts (no result claimed): `Reorder-a1` (missing `Nonempty` instance), `Plug-a1` (missing object, then the dependency emit), `Plug-a2`, `Plug-a3` (exit 1: `if` rewriting and two nonnegativity facts). `#print axioms`: every new theorem `[propext, Classical.choice, Quot.sound]`.

## Obligation list after round 207

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls OPEN: non-fresh chain DONE (round 206); terminal averaged consumer and composition DONE conditional on `FreshChainBound`; generic trees-first DONE; open: `FreshChainBound` at `eps = threeTermN n W Q`.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 203.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
