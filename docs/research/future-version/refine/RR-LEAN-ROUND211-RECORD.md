Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment `genN` (round 207's `RR_end_N_of_fresh`).
Terminal-arm target: PROVED CONDITIONALLY. `FreshChainBound C D (threeTermN n W Q)` is established (`freshChainBound_of_budget`) and `RR_end_N_of_fresh` is instantiated at `eps = threeTermN n W Q` (`RR_end_N_ref`), under the named query-count premise `RefBudget C D Q W` (below) together with the premises that `RR_end_N_of_fresh` already carries (`viewBudget`, `advBudget`, `inventory`). `RefBudget` is not derived from round 203's `AdvBudgetN` in this round; that derivation is the remaining blocker. Status: target not yet established.

# Round 211

Seven new modules in `lean/refine/`: `AspisRR211Salts`, `AspisRR211Ref`, `AspisRR211Gen`, `AspisRR211Term`, `AspisRR211Inv`, `AspisRR211Chain`, `AspisRR211Fresh`. No earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries beyond the query-count budget `RefBudget`. No counterexample to any requested statement was found.

## Item 1: the run-state invariant `ha` (proved)

`AspisRR211Salts.lean`
- `RepInv N z` (Salts:40): the history of the state has `j` replies and `j` finished calls plus the calls to come make `N`. `TabInv tape K z` (Salts:47): the history of a ready state holds the derivation addresses of its call with the answers of `K`.
- `sample_table` (Salts:95), `adv0_inv` (Salts:104), `midR_inv` (Salts:130): both invariants hold after the sampler, after `adv0`, and after round 209's `midR`, on every oracle `K`, from a state satisfying `RepInv`. The only property of the sampler used is that its log lists the 262,144 derivation entries and the read at `[]` with the answers of `K` (`foldl_put_some`, Salts:52).
- `stagedTau_derive` (Salts:151): the staged table holds `(tau c).2 i` at the derivation address of call `c`, position `i` (premise `GoodTape`).
- `addr_of_ready` (Salts:161), `midR_addr` (Salts:190): on `K = complete cur H` with `cur` extending the staged table, the leaf addresses `addrS tape z` of a ready state satisfying both invariants are `LA ((tau c).2 i)` for a call `c < N`. This is the premise `ha` of round 210's `tree_log_danger_staged`.
- `updSR_inv` (Salts:200), `initial_inv` (Salts:210): the update keeps `RepInv` and the start property; the initial state satisfies them.
What this establishes: `ha` for every stage of the root-only chain, from the invariants and the staged table only. What it does not establish: anything about the tree log (item 3).

## Item 2: honest-read-free reference programs (proved)

`AspisRR211Ref.lean`
- `StR` (Ref:46), `toR` (Ref:51): the run state without histories. `postRef` (Ref:57): `postR` without its two leaf reads, same reply. `adv0Ref` (Ref:64): the adversary's reads, an honest call being the read at `[]` of the public sampler. `midRef` (Ref:70). `subRef` (Ref:78), `runRefG` (Ref:85), `runRef0` (Ref:92), `finRef` (Ref:97): the final stage, the adversary's reads, its submission and the verifier on the forged input.
- `witness_sub` (Ref:104), `runC_zero` (Ref:127): for a campaign without honest call left, `witnessFreeGame` of `advOf P` is a pure replay of the adversary's reads, and round 201's `runC` equals `runRef0` as programs, for every history.
- `InsRel E ref real` (Ref:137): `real` is `ref` with entries satisfying `E` inserted. Lemmas `InsRel.refl`, `append`, `mono`, `skips`, `ins_right`, `mem` (Ref:143 to 173).
- `postR_split` (Ref:209), `postR_ext` (Ref:220): on every oracle, `postR` and `postRef` have the same reply, and the log of `postR` is the log of `postRef` followed by the two leaf reads.
- `adv0_split` (Ref:229), `midR_split` (Ref:269): on every oracle, `adv0` and `adv0Ref` (respectively `midR` and `midRef`) have the same state up to `toR`, and the log of the real program is the log of the reference with entries at derivation addresses of calls below `N`, and (after a tree) the two leaf reads, inserted.
- `runR_fresh_zero` (Ref:296), `runR_after_zero` (Ref:302): the terminal arm. For a campaign without honest call left, `runR` from a fresh state equals the reference program, and from a state after its tree has the outcome of `finRef` and a log that is that of `finRef` with the two leaf reads of `postR` inserted.
What this establishes: the programs of the chain differ from the reference only by reads at private keys, as inserted entries. What it does not establish: the honest simulator calls of `runC` for a campaign with honest calls left are not replaced (the chain never runs them: its final stage has no call left, `run_vs_fin`).

## Item 3: the chain induction (proved, with the premise `RefBudget`)

`AspisRR211Gen.lean`: `lazy_le_tables` (Gen:29) compares lazy means of two programs on two tables oracle by oracle at the completions of the two tables by the same background oracle; `insrel_cacheWrites` (Gen:38); `eval_agree_danger` (Gen:58); `chainF_bounds` (Gen:63).

`AspisRR211Term.lean`: `finG`, `updRoot`, `refProg rho D k z` (Term:29 to 41), the reference run from a state with `k` trees to come, with the tree of call `j` replaced by its root `rho j`; `runRefG_tail` (Term:50), the last reads of the final stage are the verifier's reads on the outcome; `terminal_transfer` (Term:67): let `Lf` end with the verifier's reads on the outcome `o`, be consistent with an oracle `K'` and contain no `danger` input, let `Lr` be `Lf` with `danger` entries inserted; if every query that supplies a label is a `danger` input, the round-64 first-bad event on `(Lr, o)` does not occur.

`AspisRR211Inv.lean`: `rootT`, `rho_x` (named `ρx` in the source), `AfterInv`, `StInv x z` (Inv:35 to 47), the invariant of a state at the start of a stage for a carrier point `x`; `cw_pres` (Inv:50); `finG_tail` (Inv:81); `ha_of_table` (Inv:94); `tree_log_len_staged` (Inv:110); `midR_ready`, `midR_ready_info` (Inv:138, 154); `privE_dang` (Inv:181): every private read of a stage from a state satisfying `StInv x` is a danger input of `x` (`dict_derivation`, `dict_salt`).

`AspisRR211Chain.lean`
- `chainX`, `ChainInv` (Chain:31, 37).
- `run_vs_fin` (Chain:46), `chain_zero` (Chain:71): the final stage. The chain's final score on the whole real log is at most the indicator that some read of the reference log is a danger input (`terminal_transfer` with `run_vs_fin`).
- `step_B` (Chain:116), `chain_le_ref` (Chain:251). Statement of the top theorem, for `x : XN N TT` with `hg : GoodTape N (tapeOf (tauX x))` and `inj : Function.Injective (tauEquiv N (tauX x)).2`, every `k`, forest `g : Fin k -> FullTree TT`, `y : YS`, caches `cur`, `cu` and reference log `rl` with `ChainInv x k g y cur cu rl`: `chainX x D k g y cur <= lazyMean (refProg (rho_x x) D k (toR y.1)) cu (fun s => if exists e in rl ++ s.1, DangerN TT x e.1 then 1 else 0)`. `ChainInv` holds: `k <= N`; the forest of the stage is `x.2.2.2` from call `N - k`; `StInv x y.1` and `y.1.stages = k`; `cur` extends the staged table; `cur` and `cu` agree off the danger inputs; the real log `y.2` is the reference log `rl` with danger entries inserted; every entry of `rl` is in `cu`.
The induction compares each stage oracle by oracle: if the reference stage reads a danger input the right side is 1; otherwise the two oracles agree on the reference reads, the real stage is the reference stage with private entries inserted (`midR_split`), every private entry (`privE_dang`) and every tree entry (`tree_log_danger_staged`, round 210, with `ha` from item 1) is a danger input, the invariant is kept (`extends_reads`, `extends_partial`, `insrel_cacheWrites`, `cw_pres`, `tree_log_len_staged`), and the induction hypothesis applies.

`AspisRR211Fresh.lean`
- `RefBudget C D Q W` (Fresh:34): for every `rho : Nat -> State` and every oracle `J`, `firstReads emptyTable` of the log of `refProg rho D n (toR (St.fresh C 0 [] [] 0 initial))` on `J` is at most `Q` and `Round178.distinctW` of that log is at most `W`.
- `chain_pointwise` (Fresh:66), `kernel_ref` (Fresh:124), `mean4_reorder` (Fresh:103), `mean_tau_split` (Fresh:119): the chain value of round 209 at every good tape-and-salts vector is at most the danger mass of the reference run for the carrier point; the average over `(tau, labels, children)` at a fixed root vector is at most `threeTermN n W Q` (`kernel_XN_dict`, round 210, with `capped_hit_law`, round 182, for the cap).
- `freshChainBound_of_budget` (Fresh:169): `RefBudget C D Q W -> FreshChainBound C D (threeTermN n W Q)`.
- `RR_end_N_ref` (Fresh:195): the statement of `RR_end_N_of_fresh` with `eps := threeTermN n W Q`, premises those of `RR_end_N_of_fresh` (`viewBudget`, `advBudget`, `inventory`, with `eps` and `FreshChainBound` replaced by `W Q` and `RefBudget C D Q W`). The terms of the bound are `RR_end_N_of_fresh`'s: mean FreshKS score, `(Q_H + QSc n + 1111) C(264,22)/C(262144,22)`, `threeTermN n W Q = W Bc/2^256 + Q Sc/2^256 + Q Gc/2^256`, the sum over calls `j` of the per-call terms written in round 207's statement, `collisionEps (QN n Q_H)`, the sum over calls of `(Qv_m + 262,144 Qv_m)/2^256`, and `C(n,2)/2^256`. No bit figure is derived.

## Hypotheses

- `RefBudget C D Q W`: a query-count budget on the reference run (the adversary's own reads, one public read per honest call, the public reads of the published code after the tree, the verifier's reads), on every oracle and every root vector. It constrains how many reads there are and how many distinct label windows they cover, not which addresses the adversary reads or what it submits. It is satisfiable: for a campaign whose adversary makes at most `R` reads whatever answers it receives, it holds with `Q` the sum of `R`, one public read per honest call, the public reads of the published code and the verifier's reads (argued, not compiled). It is not derived from `AdvBudgetN C Q_H`: the missing step is that every root vector is the root vector of some oracle at which the real run's reads include those of the reference run (realising the roots, then `midR_split` and `runR_after_zero` on one oracle). It is named, not proved.
- `chain_le_ref`: `GoodTape N (tapeOf (tauX x))` (distinct seeds), injectivity of the pre-sampled salts, `ChainInv`. `internal TT = 262143` is proved (`perfect18_internal`).
- `adv0_split`, `midR_split`: `j + m = N` (call index and calls to come); `StInv`/`RepInv` for the state.
- `terminal_transfer`: label queries are danger inputs, consistency of the log with an oracle, absence of danger inputs in the reference log.
- `RR_end_N_ref`: those of `RR_end_N_of_fresh` and `RefBudget`.
Nothing here restricts what the adversary submits or queries. The one set-option used is `linter.constructorNameAsVariable false` for `step_B` (the linter's own whnf of the large dependent types of the tree samples exceeds the default heartbeats; no heartbeat or recursion limit is raised).

## Remaining blockers

1. `RefBudget` from `AdvBudgetN` (obligation 9): realising an arbitrary root vector by an oracle and comparing the real and reference logs on that oracle; then the constants `W`, `Q` of the final statement against `AdvBudgetN`'s `Q_H`.
2. As after round 207: the `FreshKS` mean at the N-call trace length, the fresh-salt inventory, obligation 15 (real per-attempt derivation).
3. Replacing the honest simulator calls of `runC` for a campaign with honest calls left is not needed by the chain and not done.

## Receipts

`RR-LEAN-ROUND211-RECEIPTS.json` (search path in `RR-LEAN-ROUND211-LEAN-PATH.txt`, the same ordered list as round 210, merged `origin/future-version` first). Accepted attempts, each exit 0, swap 0, caps MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0: `rr-r211-Salts-a7` / `-e1`, `rr-r211-Ref-a7` / `-e3`, `rr-r211-Gen-a3` / `-e1`, `rr-r211-Term-a1` / `-e1`, `rr-r211-Inv-a4` / `-e1`, `rr-r211-Chain-a10` / `-e1`, `rr-r211-Fresh-a8` / `-e1` (check and emit). Replaced attempts (no result claimed): `Salts-a1` to `a6` (a kernel memory error from a `rfl` on the 262,144-entry sampler list, replaced by a generic lemma over an abstract list; a timeout from `show` on `midR`; goal form after `eval_bind`), `Ref-a1` to `a6`, `Ref-e1`, `Ref-e2` (termination of the final stage on `CampN 0`, replaced by an index-generic definition; a first form with sublists replaced by the insertion relation `InsRel`; `PrivE` made state dependent), `Gen-a1`, `Gen-a2`, `Inv-a1` to `a3` (defs over `FullTree TT` are `noncomputable`: code generation of the type exceeded the heartbeat limit), `Chain-a1` to `a9`, `Fresh-a1` to `a7`. `#print axioms`: every new theorem `[propext, Classical.choice, Quot.sound]` (`insrel_cacheWrites`, `cw_pres`: `[propext]`; `eval_agree_danger`: none).

## Obligation list after round 211

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls: non-fresh chain DONE (round 206); terminal averaged consumer and composition DONE conditional on `FreshChainBound` (round 207); trees-first, carrier identification, root separation, root-only chain DONE (rounds 207 to 209); dictionary, first-danger lemmas, one-tree census (round 210) DONE; run-state invariant, honest-read-free reference programs, chain induction and `FreshChainBound C D (threeTermN n W Q)` DONE under `RefBudget C D Q W` (round 211); open: `RefBudget` from `AdvBudgetN`, the `FreshKS` mean at the N-call trace length, the inventory.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 203.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
