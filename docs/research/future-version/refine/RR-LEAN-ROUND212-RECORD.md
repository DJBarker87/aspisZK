Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment `genN`.
Terminal-arm target: the terminal-arm bound of round 211 (`RR_end_N_ref`) is composed with the RR-KS and RR-SALT results into one statement (`RR_end_N_composed`). It remains CONDITIONAL on the named query-count premise `RefBudget C D Q W`, which is NOT derived from `AdvBudgetN` in this round. Item 1 (RefBudget from AdvBudgetN) was not reached. Status: target not yet established.

# Round 212

One new module in `lean/refine/`: `AspisRR212Composed.lean` (source sha256 in the receipts file). No earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries beyond query-count budgets.

## Item 2: the composed N-call END bound (proved, with the premise `RefBudget`)

`AspisRR.Round212.RR_end_N_composed` (`AspisRR212Composed.lean`, after the module header). For every `n`, campaign `C` (queries and honest calls in any order, any submitted input), decoder `D`, `iv`, `Q_H`, `coins`, `Qv`, `W`, `Q`:

mean over tapes `t : Fin n -> State` of `weakMass (erase (genN (extTape t) C D))` is at most

1. `Round190.ksEps (traceLenN n + Q_H)`
2. `(Q_H + QSc n + 1111) * C(264,22) / C(262144,22)`
3. `threeTermN n W Q`
4. `sum_{j<n} [ ((Qv j + 262142 Qv j) + 262143 Qv j)/2^256 + ((Qv j + 262142 Qv j) + 2 Qv j)/2^256 + duplicateEps 262142 + Pal/2^256 ]`
5. `Round159.collisionEps (QN n Q_H)`
6. `sum_{m<n} (Qv m + KK Qv m)/2^256`, `KK = 262144` (the statement of round 207 writes the term with `KK`)
7. `C(n,2)/2^256`.

Premises: `viewBudget`, `advBudget : AdvBudgetN C Q_H`, `hb : RefBudget C D Q W`, and the parameters `coins`, `iv`, `Qv`, `W`, `Q`.

Origin of each term:
- 1: `Round190.ksEps` (round 190) at `traceLenN n + Q_H`; the mean-FreshKS bound is `RoundKS1.mean_freshKS_N` (RR-KS round 1, `AspisRRKS1Prover.lean`), premise `AdvBudgetN`. It replaces the mean `FreshKS` score term of round 207.
- 2: round 207 `RR_end_N_of_fresh` (the capped-label arm; round 196 `RR_end_collision_partition_N_average_term`, with round 203's first-read budget `QN`).
- 3: round 211 `freshChainBound_of_budget` (rounds 182, 209, 210, 211): `threeTermN n W Q = W Bc/2^256 + Q Sc/2^256 + Q Gc/2^256`.
- 4 and 6: round 207 `RR_end_N_of_fresh`: per-call alias, duplicate and view terms (round 160 `duplicateEps`, round 206 `Pal`) and per-call view collision terms; the view budgets are `Qv`.
- 5: round 159 `collisionEps` at `QN n Q_H = Q_H + traceLenN n + 1111` (round 203 `genN_budget`).
- 7: round 207 distinct-seed term.
The fresh-salt inventory (premises `address`, `coord`, `inventory` of round 207) is discharged by `RoundSalt.fresh_salt_inventoryN` through `RoundSalt.RR_end_N_of_fresh_inventory` (RR-SALT round 1, `AspisRRSaltInventory.lean`). The exact terms are those the three composed theorems give; the proof is `linarith` over them.

Remaining premises, classified:
- `advBudget : AdvBudgetN C Q_H`: query-count budget on the adversary's own reads, every injective tape and every oracle. Allowed class.
- `viewBudget`: query-count budget on the views, `(viewN t H' C m).1.length <= Qv m`. Allowed class.
- `hb : RefBudget C D Q W`: query-count budget on the reference run (adversary reads, public reads of the published code, verifier reads) on every oracle and every root vector, with the number of distinct label windows at most `W`. Allowed class by form; not derived from `AdvBudgetN`. OPEN OBLIGATION.
- `coins : HonestIdeal.Coins`: a parameter carried by round 207's statement; it occurs in no term of the conclusion.
- Hash and count premises: none beyond the above in this statement.

## Item 1: RefBudget from AdvBudgetN (not proved; where it stopped)

No counterexample was found. The step needed is a realisation lemma: for every root vector `rho` and oracle `J` there are an injective tape `t` and an oracle `H` such that the real run `genN (extTape t) C D` on `H` has, as adversary-origin reads, exactly the reads of the reference run on `(rho, J)`, so that `AdvBudgetN C Q_H` bounds the adversary part of the reference run by `Q_H`; the remaining reference reads (one public read per call, the public reads of the published code, the verifier) are then counted by `jointLog_length`-style lemmas to give `Q = QN n Q_H` and a window bound `W`. The obstruction is the realisation itself: the real run's roots are values of `H` at the top-node input addresses, which depend on `H` below them and on the tape's salts, and the reference run's adversary reads under `J` must not hit those addresses with a different answer. A proof needs a freshness argument over the tape (or a steering of `H` at unread addresses) together with the structure of `Round77.buildProgram`'s address sequence, for `n` sequential calls. That was not started in this round.

## Receipts

`AspisRR212Composed.lean`: attempts `rr-r212-Composed-a1` and `a2` exit 1 (the name `RoundKS1.ksEps` does not exist; the definition is `Round190.ksEps`; a2 reran the unchanged source because the edit had not been applied), `a3` exit 0, 3.07 s wall, peak RSS 4,743,504 KiB, swap 0, cgroup cap MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. `#print axioms RR_end_N_composed`: `[propext, Classical.choice, Quot.sound]`. The objects of `AspisRR211Fresh`, `AspisRRKS1End` and `AspisRRSaltInventory` are reused by reference from their lanes' unchanged sources (source hashes equal to the committed files); nothing else was compiled. Receipts file: `RR-LEAN-ROUND212-RECEIPTS.json`; search path: `RR-LEAN-ROUND212-LEAN-PATH.txt`.

## Obligations closed at model level

Obligation 9 (terminal-arm mass bound for N calls): the three arms are now one statement, with the `FreshKS` mean at the N-call trace length (RR-KS) and the inventory (RR-SALT) closed inside it. Open: `RefBudget` from `AdvBudgetN`.

Out of scope: the real program; any bit figure.
Status: target not yet established.
