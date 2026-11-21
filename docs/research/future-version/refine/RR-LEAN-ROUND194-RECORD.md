Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to `genN` (round 191, `RR_end_collision_partition_N`, whose hypothesis `outside : OutsideTarget (genN tape C D) D eps_outside` is the adversary-origin arm).
Terminal-arm target: NOT proved for N calls. `OutsideTarget` for N calls is NOT proved and no Outside constant is established this round. Item 1 is proved in full; item 2 (the fresh-answer lemma for the lazily sampled oracle) and item 3 (the adversary-origin arm of `mass`) are not proved; one complete-oracle ingredient of item 3, the seed test (A), is proved.

# Round 194

Three new modules under `lean/refine/` (`AspisRR194Canon`, `AspisRR194Agree`, `AspisRR194Seed`); no earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries. Status: target not yet established.

## Item 1: canonical view and its composition with the product law (proved)

`canonBlocks tape H k C h` (Canon:64) is defined by recursion on `C : CampN n`: an adversary read gives one `adv` block and continues with the extended history; an honest call gives one `call` block built from the named step functions `stepP` (sampler run of call `k`, Canon:32), `stepHx` (history at the call, Canon:37), `stepC` (published code run on that history, Canon:41), `stepH'` (history after the call, Canon:46), followed by the blocks of the continuation. `viewN tape H C m` (Canon:120) is the pair (log, origin list) of the blocks of `canonBlocks tape H 0 C Round168.Fixed.initial` before the `m`-th call block, with `Round193.before`. It is a function of the tape for each oracle.

Theorems, for every campaign, tape, oracle:
- `canon_facts` (Canon:84): `Round193.Facts tape H C k j xs hs q h (canonBlocks tape H k C h)` whenever `h.replies.length = k`. The canonical blocks carry every fact `game_blocks` gives (log, origins, visits, call count `n`, `Good`).
- `canon_prefix` (Canon:125), `viewN_congr` (Canon:164): for tapes agreeing below `m`, the blocks before call `m` agree (`BlkEq`) and `viewN tape H C m = viewN tape' H C m`. `viewN_update` (Canon:173): `viewN (Function.update tape m s) H C m = viewN tape H C m`.
- `view_unique` (Agree:158) and `canon_view_agrees` (Agree:214): for ANY block list `bs` with `Facts tape H C 0 0 [] [] 0 Round168.Fixed.initial bs`, `viewN tape H C m = ((before m bs).flatMap Blk.log, (before m bs).flatMap Blk.orig)`, for every `m` (also `m >= n`). Reason: the origin list is the same for every decomposition; each call block's sampler segment has length 262145 (`good_wide`, `cnt_flat`), so the prefix before call `m` holds exactly `m * 262145` sampler-origin entries and ends at the `(m*262145+1)`-th one (`split_sampler`); the log prefix has the length of the origin prefix. The comparison is at the level of log and origin lists, which is all the view contains; adversary blocks may be split in several ways, so block-by-block equality is not claimed.
- `seed_fresh_given_view` (Canon:208): for the finite tape `t : Fin a -> State` read as an infinite tape by `extTape` (Canon:182; zero-padded by `Classical.arbitrary`, never read below `a`), `m : Fin a`, every oracle `H`, campaign `C` and every `G : (log, origins) -> State -> Q`:
  `mean_t G (viewN (extTape t) H C m) (t m) = mean_t mean_s G (viewN (extTape t) H C m) s`.
  This composes `viewN_congr` (through `view_inv`, Canon:198) with round 193's `mean_split_coord`. It says: for each fixed complete oracle, the seed of call `m` is uniform and independent of the view before call `m`; `G` may depend on the sampler segment of call `m` because that segment is a function of `t m` (`sampleN_congr`).

What this establishes: the view before call `m` is a function of the tape, invariant under changing coordinate `m` and later ones, and the independence of the seed from it, for every fixed oracle. What it does not: any statement about the lazily sampled oracle (`mass`), any probability bound on an event.

## Item 2: the fresh-answer lemma (not proved)

The statement for the first read of an address needs the lazy oracle, where `mass T E = lazyMean (materialize T) emptyTable ...`, and a swap of the tape mean with `lazyMean`. The tree `genN tape C D` depends on the tape through the derivation addresses `deriveN tape a i`, so `mean_t lazyMean (tree t)` cannot be rewritten as `lazyMean (single tree) (mean_t ...)` (round 123's `mean_lazy_comm` is for tape-independent programs). Item 1 proves the prefix invariance for each complete oracle; lifting it to the tree prefix (the tree of the game up to the first derivation read of call `m` is the same for all `t m`) and then pre-sampling (`Round102.presample_cell`, `presample_distinct`) at the derivation addresses is the missing step. No counterexample was found to the statement of item 2 or 3 as worded.

## Item 3: the adversary-origin arm (not proved; seed test (A) proved for each complete oracle)

`seed_test_A` (Seed:51): for every oracle `H`, campaign `C`, `m : Fin a` and `Qa` with `|advEntries (viewN (extTape t) H C m)| <= Qa` for every tape `t`:
`mean_t [ some adversary-origin entry q of the view before call m has q = deriveN (extTape t) m i for some i ] <= Qa / 2^256`.
`deriveN_slice` (Seed:32): the seed occupies bytes `[|privateTag 6| + 32, +64)` of every derivation address, so an entry fixes at most one seed; the count is `list_seed_guess` (round 123). The hypothesis `Qa` is a budget on the adversary entries before call `m` for every tape (a premise named by the brief's `Qa`, not a constraint on what is queried: it bounds how many queries are made). The statement is for fixed `H`; it is not a statement about `mass`.
The salt guess (B), the first-read bookkeeping, the sum over calls and `OutsideTarget` (and so the constant `Qa_sum * (1 + 262,144) / 2^256`, with `Qa_sum <= Qa * N`) remain as stated in round 192 and are NOT established here.

Obligation list after round 194:

1. to 8. as after round 186.
9. as after round 191.
10. as after round 186.
11. as after round 189 for two calls. For N calls: sampler-origin arm DONE structurally (round 192); visited-call classification DONE; seed independence for each complete oracle DONE (`viewN_congr`, `seed_fresh_given_view`, `canon_view_agrees`); seed test (A) for each complete oracle DONE (`seed_test_A`); tree-level lift to the lazy oracle (fresh-answer lemma), salt guess (B) and `OutsideTarget` OPEN, in the averaged form with `Qa_sum`.
12. as after round 189.
13. as after round 191.
14. as after round 191 (honest-run classification `saved_exactN`; first-read budget and fresh-salt inventory OPEN).

## Hypotheses

`seed_test_A` takes the budget premise `budget` above. Every other theorem has no premise other than its explicit variables (`agree`, `hk`, the `Facts` hypotheses of `view_unique`). No structure carries a conclusion.

## What is not claimed

Out of scope: the real program; any bit figure. No bound on `mass` is derived. Redirect resistance of observed proofs is not established.

## Validation and receipts

Entry revision `653a3134abf`; `origin/future-version` already contained in the branch. Each module compiled in the X20 environment from the committed source (hash in the receipts), `lean -j1 -M7000 -DElab.async=false`, dependency objects reused, one capped scope (8 GiB max, 6 GiB high, no swap) per compile, in dependency order, each imported module's object emitted once from the same source. The first row is the object emission of round 193's unchanged `AspisRR193Marginal.lean` (whose compile result is the round 193 receipt `rr-r193-Marginal-x2`), needed because that round did not emit its object; no new result is claimed from it. Receipts: `RR-LEAN-ROUND194-RECEIPTS.json`; path list `RR-LEAN-ROUND194-LEAN-PATH.txt`, sha256 `d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`. Only propext, Classical.choice and Quot.sound occur. Raised limits: none.

| Module | Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| `AspisRR193Marginal.lean` (object emission) | `rr-r194-Marginal-emit` | 0 | 0:01.50 | 4624540 | 0 |
| `AspisRR194Canon.lean` | `rr-r194-Canon-a4` | 0 | 0:01.79 | 4637204 | 0 |
| `AspisRR194Agree.lean` | `rr-r194-Agree-a7` | 0 | 0:01.92 | 4642436 | 0 |
| `AspisRR194Seed.lean` | `rr-r194-Seed-a1` | 0 | 0:01.68 | 4636452 | 0 |

Earlier attempts (`rr-r194-Canon-a1` to `a3`, `rr-r194-Agree-a1` to `a6`) were against changed sources (recursion-depth and kernel-memory failures from definitional unfolding of the concrete sampler, a reserved word, a `simp` on a 262144-fold replicate; each repaired by abstracting the offending term) and are not receipts. Two of them (`rr-r194-Agree-a4`, `a5`) were launched on a source that was identical to, or unchanged after a failed edit of, the previous attempt; this was an error in running, not a new result. No proof was rerun with larger limits.

Out of scope: the real program; any bit figure.
Status: target not yet established.

landing check exits 0
