Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment `genN` (round 207's `RR_end_N_of_fresh`).
Terminal-arm target: NOT proved. `FreshChainBound C D (threeTermN n W Q)` is not established, so `RR_end_N_of_fresh` is not instantiated at `threeTermN`. This round delivers item 1 of the brief (the dictionary and the decoders), the generic part of item 2 and its first stage, and generic and one-tree parts of the census of item 3. The first-danger coupling of the root-only chain with the reference campaign, the run-state invariant on the salts, and the chain induction are not reached.

# Round 210

Four new modules in `lean/refine/`: `AspisRR210Dict`, `AspisRR210First`, `AspisRR210Tree`, `AspisRR210Stage`. No earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries. Status: target not yet established.

## Item 1: the dictionary and the decoders (proved)

`AspisRR210Dict.lean`
- `seedDecodeN n` (Dict:47): `fun _ input => input.take 101`; the last 32 of those bytes are the seed bytes of a derivation address (37 bytes of tag, 32 of salt, 32 of seed).
- `guardDecodeN n` (Dict:52): `fun g input => if g.val % 524287 < 262144 then input else (input.drop 1).take 32`; the whole query (whose last 32 bytes are the salt of a leaf address) for a salt guard, the 32 bytes after the first byte (the left child value of a node address) for a child guard.
- `tauX x` (Dict:56): the seed-and-salt coordinates of round 195 of a carrier point `x : XN n T`. `DangerN T x input` (Dict:60): round 183's `abstractDanger` at `x` with these decoders; `tapeOf_tauX`: `tapeOf (tauX x) a = x.1 a`.
- `dict_derivation` (Dict:95): `DangerN T x (deriveN (tapeOf (tauX x)) a p)` for every call `a : Fin n`, position `p` (a seed guess for seed `a`).
- `dict_salt` (Dict:148): `DangerN T x (LA (nth (saltListN x.2.1 a) e))` for `e < 262144` (a guard guess for the salt guard of call `a`, entry `e`).
- `dict_hidden` (Dict:165): `DangerN T x (hidAddr n (tauEquiv n (tauX x)).2 j)` for every hidden coordinate `j` (a salt guess for the salt of the leaf of hidden coordinate `j`).
- `dict_node` (Dict:183): `DangerN T x (nodeAddress (nth (childListG (leafValN a x.2.2.1) T (x.2.2.2 a)) k) r)` for `k < 262143` and every `r` (a guard guess for the child guard of entry `k`).
- `kernel_XN_dict` (Dict:211): round 208's `kernel_XN_fixed_roots` at `seedDecodeN n`, `guardDecodeN n`, with the danger event written `DangerN`.
- Support: `derive_take`, `derive_suffix` (layout of the derivation address), `perfect_leaves_range` (the leaves of `perfect m i` are `range' (i * 2^m) (2^m)`), `nth_saltListN` (entry `e` of the salt list of call `a` is the salt at position `e`), `guardOf` with `guardCall_guardOf`, `guardOf_mod`, `gdN_guardOf`.
What this establishes: every key of the staged table (derivation addresses, hidden leaf addresses) and every address of an honest tree (leaf addresses of salts, node addresses by their left child value) is, for the coordinates of `x`, an input on which round 183's `abstractDanger` holds. What it does not establish: any statement about the chain's programs.

## Item 2: the first-danger coupling (generic part and first stage; instance not reached)

`AspisRR210First.lean`
- `danger_mass_agree` (First:45): for every program `p` and tables `t`, `u` with `t input = u input` off `danger`, `lazyMean p t (indicator of a danger query in the log) = lazyMean p u (same)`. Composition of round 167's `firstUnsafe_detect_law` and `firstUnsafe_lazyMean_eq`; stated here for the mass of the danger event itself.
- `lazy_le_danger_mass` (First:56): a score at most the danger indicator of the log has `lazyMean` on `t` at most the danger mass on `u`.
- `agree_cacheWrites_both`, `agree_cacheWrites_danger` (First:67, 79): agreement off `danger` is kept when the same entries are written into both tables, and when entries with danger addresses are written into one table (round 167's `cacheWrites_safe`).
- `staged_none_off_danger`, `staged_agree_empty` (First:87, 95): `stagedTau (tauX x) x.2.2.1 k = none` for every key `k` that is not a danger input of `x`; the staged table and the empty table agree off `DangerN T x`. Uses `dict_hidden`, `dict_derivation`.
- `first_stage_danger_agree` (First:102): for every program `p`, the danger mass of `p` on the staged table equals its danger mass on the empty table.
- `terminal_first_bad_danger` (First:111): `terminalFirstBadN x.2.2.1 D z` implies a read of `(Round64.terminal D z).1` that is a danger input of `x` (the label arm).
What this establishes: for the reads of the adversary's program before any stage's tree is installed, the first-danger comparison with the reference table is an equality. What it does not establish: the comparison for the chain, whose programs also contain honest private reads (see below).

## Item 3: census of one tree stage (generic part; run-state invariant not reached)

`AspisRR210Tree.lean`
- `root_projS` (Tree:38): under `hlv` on the leaves (the installed answer, else the sample, equals `lv i x`), the root read from `projS a t tree f` is `rootG lv tree f`.
- `log_keys` (Tree:47): every entry of `PartialTree.log a t tree (projS a t tree f)` has an address `a i` for a leaf `i` of the tree, or `nodeAddress v r` with `v = nth (childListG lv tree f) k`, `k < internal tree`.
- `tree_log_danger` (Tree:97): with `lv = leafValN c x.2.2.1`, leaf addresses of the form `LA (nth (saltListN x.2.1 c) e)`, and `internal TT = 262143`, every log address is a danger input of `x` (`dict_salt`, `dict_node`).

`AspisRR210Stage.lean`
- `vals_at`, `staged_leaf_cell` (Stage:31, 35): on `stagedTau (tauX x) x.2.2.1` with injective salts, the cell read at `LA (x.2.1 (c, i))` is `leafValN c x.2.2.1 i`: the hidden label for `i >= 2`, the sample for `i < 2`.
- `tree_log_danger_staged` (Stage:83): if the address function `a` of the tree stage of call `c` satisfies `a i = LA (x.2.1 (c, i))` for `i < 262144` (premise `ha`), every address of the log of the tree evaluated at `projS a (stagedTau (tauX x) x.2.2.1) TT (x.2.2.2 c)` is a danger input of `x`.
Retained premise: `ha`, the run-state invariant that the leaf addresses of the chain's tree stage are the salt addresses of `x`; also `internal TT = 262143` and injectivity of `(tauEquiv n (tauX x)).2` (on the branch of round 203's chain). `ha` is not proved: the chain reads the salts from the table of the run's history (`saltsN tape hx`), and the invariant that this table agrees with the staged table at the derivation addresses is part of the chain induction.

## Where the work stops

1. Programs of the chain. `midR` runs `adv0`, whose `.call` case runs the honest sampler `sampleN tape j 0` (262,144 reads at the derivation addresses of the call, private keys), and `postR` ends with two reads at the leaf addresses of the salts at positions 0 and 1 (private keys; the answers are discarded and the reply is `some (proofInput x root)`). The final stage `runC` ends with `witnessFreeGame (sampleN tape) (simr tape) ..` and the verifier, which also run the honest sampler and the code of a call. The reference `p_rho` must not contain those reads. What is needed, and not written: a public version of `midR` and `runR` (no history table, no salts; the call index from `hx.replies.length`) together with an evaluation lemma stating that on every oracle the two programs have the same adversary-visible reads and the same result, the honest private reads being cache hits at keys that `DangerN` covers; the reference for the final stage must treat the simulator calls of `witnessFreeGame` the same way.
2. The state invariant `ha` and the agreement of the history table of the run with the staged table at the derivation addresses, needed to apply `tree_log_danger_staged` at each stage of the induction.
3. The chain induction with the final stage: `FreshChainBound C D (threeTermN n W Q)`, then `RR_end_N_of_fresh` with every term stated.
No counterexample to any requested statement was found. Nothing in this round constrains the adversary beyond the query-count budget of round 197's `kernel_XN`.

## Hypotheses of the new theorems

`dict_derivation`, `dict_salt` (`e < 262144`), `dict_hidden`, `dict_node` (`k < 262143`), `kernel_XN_dict` (those of round 208's `kernel_XN_fixed_roots`), `danger_mass_agree`, `lazy_le_danger_mass` (agreement off `danger`; the score bound), `agree_cacheWrites_*`, `staged_none_off_danger`, `first_stage_danger_agree`, `terminal_first_bad_danger`: the displayed hypotheses only. `root_projS`, `log_keys`: `hlv` on the leaves of the tree. `tree_log_danger`: `hlv`, the leaf address form, `internal TT = 262143`. `staged_leaf_cell`: injective salts. `tree_log_danger_staged`: injective salts, `ha`, `internal TT = 262143`.

## Receipts

`RR-LEAN-ROUND210-RECEIPTS.json` (search path in `RR-LEAN-ROUND210-LEAN-PATH.txt`, same ordered list as round 209, merged `origin/future-version` first). Accepted attempts, each exit 0, swap 0, caps MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0: `rr-r210-Dict-a4` / `-e1`, `rr-r210-First-a2` / `-e1`, `rr-r210-Tree-a3` / `-e1`, `rr-r210-Stage-a1` / `-e1` (check and emit). Replaced attempts (no result claimed): `Dict-a1` to `a3` (missing namespaces in the opens; a `rewrite` goal left open), `First-a1` (argument count of `lazyMean_mono`), `Tree-a1`, `Tree-a2` (a `congr` that peeled the index; `hlv` stated for all leaf numbers, replaced by a premise on the leaves of the tree). `#print axioms`: every new theorem `[propext, Classical.choice, Quot.sound]` (`root_projS`: `[propext]`; `agree_cacheWrites_*`: `[propext]`).

## Obligation list after round 210

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls OPEN: non-fresh chain DONE (round 206); terminal averaged consumer and composition DONE conditional on `FreshChainBound` (round 207); trees-first, carrier identification, root separation, root-only chain DONE (rounds 207 to 209); dictionary, decoders, generic first-danger agreement, staged-table census, one-tree census under premise `ha` DONE (round 210); open: public (honest-read-free) reference programs for the stages and the final stage, the run-state invariant `ha`, the chain induction giving `FreshChainBound` at `eps = threeTermN n W Q`.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 203.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
