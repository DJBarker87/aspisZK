Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment `genN` (round 207's `RR_end_N_of_fresh`).
Terminal-arm target: NOT proved. `FreshChainBound C D (threeTermN n W Q)` is not established, so `RR_end_N_of_fresh` is not instantiated at `threeTermN`. This round delivers item 1 of the brief (the root-only chain) and reduces `FreshChainBound` to a bound on that chain's forest average; items 2 (reference campaign, census) and 3 (chain induction, final stage) were not reached.

# Round 209

Five new modules in `lean/refine/`: `AspisRR209Post`, `AspisRR209Reply`, `AspisRR209Chain`, `AspisRR209Lazy`, `AspisRR209Fresh`. No earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries. Round 208's `AspisRR208Forest` (unchanged) was emitted so that its object exists. Status: target not yet established.

## Item 1: the root-only chain (proved)

What "root-only" means here. Round 201's run state `St` keeps, after the tree of a call, the whole tree view `tr` (log and root). The root-only chain keeps `([], root)` and the history after the tree (`histAdd hx l.1`). The programs of the chain (`midR`, `runR`) read an earlier call's tree only through its root: `postR tape hx root` makes the reads of the published code after the tree and returns `some (proofInput x root)`. The log of the run so far (`y.2`), the cache `cur` and the history still carry the tree entries; they are bookkeeping that the programs read only by answering oracle reads, exactly as in the real chain. No tree value of an earlier call is removed from the cache or the log.

`AspisRR209Post.lean`
- `postR` (Post:30), `GenTree σ b tr` (Post:39): `tr` is the log and root of an evaluation `K0` of the honest tree (`indexedLog`, `indexedValue` at height 18).
- `indexedLog_length` (Post:59): every address of an indexed tree log has length 514 or 65. `saltsN_histAdd` (Post:76): for a list `L` of entries whose addresses do not have length 138, `saltsN tape (histAdd hx L) = saltsN tape hx`; the call index (`replies`) is unchanged by `histAdd`.

`AspisRR209Reply.lean`
- `postG` is round 201's `postN` with the tree height as a parameter; `postN_eq_postG` is `rfl` at height 18. Reason: a statement with the literal 18 made the kernel unfold the tree (`excessive memory consumption`, attempt `Reply-a1`); the generic height avoids it.
- `rootOf_finish` (Reply:39): the root read by `jointFinish` from the replay oracle of the log `indexedLog σ b K0 n 0` is `indexedValue σ b K0 n 0`. Uses `indexed_recover`, `replayOracle_eq`, `extended_structure`, `indexed_marker`.
- `postG_reply` (Reply:63), `post_eval_tr` (Reply:81): for `tr = (indexedLog .. K0 n 0, indexedValue .. K0 n 0)`, on every oracle `K`, `eval K (bind (postG n tape hx tr) (fun r => done r.reply)) = eval K (postR tape (histAdd hx tr.1) tr.2)`. Before: the reply program took the tree log. After: it is the program of the root and the history after the tree, with equal log and reply. `postR_hist` (Reply:75): `postR` at `histAdd hx L` equals `postR` at `hx`.

`AspisRR209Chain.lean`
- `normS` (Chain:36), `Gen` (Chain:46), `NotAfter` (Chain:41), `midR` (Chain:50), `runR` (Chain:58), `updSR` (Chain:67), `midRY`, `updRY`, `finR` (Chain:76).
- `mid_norm` (Chain:112), `run_norm` (Chain:122): for `Gen tape z`, on every oracle `midR tape (normS z)` and `runR tape D (normS z)` have the same evaluation (log and result) as `midS tape z` and `runS tape D z`.
- `adv0_not_after`, `mid_not_after`: the stage program never returns an `after` state. `norm_upd` (Chain:135), `gen_upd` (Chain:142): `normS (updS z l) = updSR z l` for `NotAfter z`, and the tree view of an evaluation of the honest tree at the address function of `z` is `Gen`.

`AspisRR209Lazy.lean`
- `lazyH_root` (Lazy:25): for every `tape`, decoder `D`, final score `F`, installed table, value `bad`, `k`, state `z` with `Gen tape z`, log and cache: `lazyH TT installed bad (midY tape) (addrY tape) updY k (z, lg) cur (finY tape D F) = lazyH TT installed bad (midRY tape) (addrY tape) updRY k (normS z, lg) cur (finR tape D F)`. An equality; no event is charged. Only hypothesis: `Gen tape z`, which holds at `St.fresh` (`trivial`).

`AspisRR209Fresh.lean`
- `fresh_chain_root` (Fresh:31): round 207's sampled fresh chain of the `n`-call run at the staged oracle equals the mean over `f : Fin n -> FullTree TT` of round 208's `chainF` with `midRY`, `addrY`, `updRY`, `finR`. Composes `chain_lawH` (round 201, with `staged_noParents`, round 203), `lazyH_root`, `sampH_forest` (round 208).
- `freshChainBound_of_root_forest` (Fresh:53), `freshChainBound_of_root_roots` (Fresh:72): `FreshChainBound C D eps` from the bound `eps` on the average, over `(tau, labels, f)`, respectively over `(tau, labels, y, rho)` with `f = rPackN y rho`, of that root-only forest chain. Hypothesis: the stated bound.

Relation to the wording of the brief. The brief allowed the equality to hold off a set of forests on which a later stage reads a non-root tree value, with that set charged by `NodeHit` / `LFe`. No such set arises: the tree log enters round 201's `postN` only through the replay oracle inside `jointFinish`, which is a pure function, and the published reply reads the root of the rebuilt tree, which is the root of the evaluation. A later read of a tree address by the adversary acts through the cache, which is unchanged in the root-only chain. Those reads are therefore not removed by this item; they belong to item 2 (every private key is a danger input).

What this establishes: the programs of the sampled fresh chain depend on the trees of earlier calls only through their roots, as an exact equality of chain values, so that round 208's `kernel_XN_fixed_roots` (roots frozen, program chosen after the roots) has the right shape to receive it. What it does not establish: any bound on the root-only chain; the reference campaign; the census.

## Items 2 and 3: not reached; where the work stops

- Item 2 (reference campaign). The reference program for `kernel_XN_fixed_roots` must not depend on the seeds, salts, labels or children. The real programs do: the sampler of call `a` reads the 262,144 derivation addresses `deriveN tape a i` (functions of the seed), and `postR` reads the leaf addresses at positions 0 and 1 (functions of the salts). So the reference is the adversary's reads together with the public reads of `postR` (the chained build from the root and the challenge), with the honest private reads removed, and the comparison is a first-danger coupling: for every oracle `H`, the run of the chain on the oracle that has the private entries installed and the run of the reference on `complete base H` have the same log up to the first read of a private key. This needs the single-program description of the chain (round 205's `chainPre` / `lazyG_pre` at the root-only instance, now available through `lazyH_root`), a pointwise comparison of the chain value with `lazyMean (budgetReference Q W [] p_rho) base` of the danger indicator, and the census. Not written.
- Item 2 (census). The decoders `seedDecode`, `guardDecode` and the dictionary from the keys of `stagedTau tau labels` (derivation addresses, hidden leaf addresses, leaf addresses at positions 0 and 1, node addresses of the forest) to coordinates of `XN` are not written; round 191's `hidden_census` is the per-call count only.
- Item 3 (chain induction, final stage). Needs item 2. The interface is `freshChainBound_of_root_roots` and `kernel_XN_fixed_roots`.
- No counterexample to any requested statement was found. The per-tape argument of round 207 stays an argument (not compiled).

## Hypotheses of the new theorems

`postG_reply`, `post_eval_tr`, `rootOf_finish`, `postR_hist`, `saltsN_histAdd`, `indexedLog_length`: the displayed hypotheses only (`post_eval_tr`: `tr` is the log and root of an evaluation; `postR_hist`, `saltsN_histAdd`: no address of the added list has length 138). `mid_norm`, `run_norm`: `Gen tape z`. `norm_upd`, `gen_upd`: `NotAfter z`. `lazyH_root`: `Gen tape z`. `fresh_chain_root`: none. `freshChainBound_of_root_forest`, `freshChainBound_of_root_roots`: the stated bound.

## Receipts

`RR-LEAN-ROUND209-RECEIPTS.json` (search path in `RR-LEAN-ROUND209-LEAN-PATH.txt`, same ordered list as round 208). Accepted attempts, each exit 0, swap 0, caps MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0: `rr-r209-Post-a2` / `-e2`, `rr-r209-Reply-a6` / `-e2`, `rr-r209-Chain-a8` / `-e2`, `rr-r209-Lazy-a7` / `-e2`, `rr-r209-Fresh-a2` / `-e2` (check and emit), and `rr-r209-dep208Forest-e1` (emit of the unchanged round 208 module, which had no object). Replaced attempts (no result claimed): `Post-a1`, `Post-e1`, `Reply-a1` to `a5`, `Reply-e1`, `Chain-a1` to `a7`, `Chain-e1`, `Lazy-a1` to `a6`, `Lazy-e1`, `Fresh-a1`, `Fresh-e1` (exit 1: a reserved word, a missing binder, a recursion limit in a statement whose argument is a stuck evaluation, a motive over a decidability instance, a kernel memory error on a statement with the literal height; or exit 0 on the source before a comment-only change). The comment-only change was followed by a re-check and re-emit of every later module. `#print axioms`: every new theorem `[propext, Classical.choice, Quot.sound]`.

## Obligation list after round 209

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls OPEN: non-fresh chain DONE (round 206); terminal averaged consumer and composition DONE conditional on `FreshChainBound` (round 207); trees-first, carrier identification, root separation DONE (rounds 207, 208); root-only chain DONE (round 209: `lazyH_root`, `fresh_chain_root`, `freshChainBound_of_root_roots`); open: the reference campaign with the first-danger coupling, the census, the chain induction giving `FreshChainBound` at `eps = threeTermN n W Q`.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 203.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
