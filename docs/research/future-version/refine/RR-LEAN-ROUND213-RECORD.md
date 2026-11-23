Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to `genN`.
Terminal-arm target: NOT further established in this round. `RR_end_N_composed` (round 212) remains conditional on `RefBudget C D Q W`. Items 1 and 2 (derivation of `RefBudget`) were not completed; item 3 was not reached. Status: target not yet established.

# Round 213

One new module in `lean/refine/`: `AspisRR213Window.lean`. No earlier file is edited, no premise or earlier theorem is changed.

## Item 1: the direct route (analysis; it does not avoid the realisation)

The pointwise comparison of round 211 (`chain_pointwise`, `chain_le_ref`) relates the staged root-only chain `chainF` to the reference program `refProg (rootFn rho)` at the carrier point. The chain is a hybrid run: its trees are replaced by the root vector `rho` of the carrier point, which is sampled independently of any oracle. `AdvBudgetN` (round 203) bounds the adversary reads of `genN (extTape t) C D` for injective `t` and every oracle `H`, where each root is a value of `H` at the top-node address determined by `t` and `H`. The hybrid is not such a run, and `kernel_ref` applies `RefBudget` at every pair (root vector, lazy oracle) because `capped_hit_law` (round 182) needs the budget for every oracle `J` at the fixed root vector `rho0`, and the average runs over every `rho0`. Hence the carrier points used by `freshChainBound_of_budget` are all pairs (rho, J), and the restatement over used carrier points is not a weakening. Reading the reference reads as a sub-log of the real run's log (`adv0_split`, `postR_split`, `midR_split`) compares two runs at one oracle but gives no oracle `H` and tape for which the real run's roots equal `rho`; the adversary's replies in the reference are functions of the roots only (`postRef`, `Round155.proofInput`). So the route reduces to the realisation of item 2.

## Item 2: realisation (not proved; no counterexample found)

Needed: for every `rho` and `J` there are an injective tape `t` and an oracle `H` equal to `J` on the reference reads of the adversary, with real roots `rho j`. Informal argument that it should hold: the reference adversary reads form a finite set `R` of at most `Q_H` entries; a tape whose derivation and top addresses avoid `R` exists by counting, and `H` is free off `R`. A formal proof needs the address sequence of `Round77.buildProgram` for `n` sequential calls and a counting argument over tapes; it was not started.

Finding (compiled, `refBudget_of_reads_width`): `RefBudget` has a window conjunct `W`. `distinctW` counts input length minus 31 per distinct input (`distinctW_le_issuedW`, round 178), so `W` is bounded by a count of reads only together with a bound `L` on the length of every input read: `RefBudget C D Q (Q * (L - 31))` follows from the first-read bound `Q` and the width bound `L` on the reference log. `AdvBudgetN` bounds the number of adversary reads, not their length. Hence item 3 as worded (premises only `AdvBudgetN` and `viewBudget`) cannot name the `W` of the conclusion: a window budget on the adversary's reads (a total-length counterpart of `AdvBudgetN`) or a length bound is a further premise of the same class (work metric on reads), and adopting it is a change of premise list that is reported here and not made. Without it the term `W Bc / 2^256` has no value to take.

## Item 3: not reached

`RR_end_N_composed` is unchanged: premises `viewBudget`, `advBudget`, `RefBudget C D Q W`, parameters `coins`, `iv`, `Qv`, `W`, `Q`.

## Theorem

`AspisRR.Round213.refBudget_of_reads_width` (`AspisRR213Window.lean`): for every campaign `C` and decoder `D`, `Q`, `L`: if every reference run (every `rho`, `J`) has first-read count at most `Q` and every input in its log has length at most `L`, then `RefBudget C D Q (Q * (L - 31))`. It is a model theorem: it derives the second conjunct from the first plus a width bound and does not derive the first.

## Receipts

`RR-LEAN-ROUND213-RECEIPTS.json`; search path `RR-LEAN-ROUND213-LEAN-PATH.txt`. Attempt `rr-r213-Window-a1`: exit 0, 3.74 s wall, peak RSS 4,716,548 KiB, swap 0, cgroup cap MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. `#print axioms`: `[propext, Classical.choice, Quot.sound]`. The objects of earlier rounds are reused from unchanged sources.

## Obligation 9 after round 213

Open: `RefBudget` first-read conjunct from `AdvBudgetN` (realisation of roots), and a window or length budget premise for `W`.

Out of scope: the real program; any bit figure.
Status: target not yet established.
