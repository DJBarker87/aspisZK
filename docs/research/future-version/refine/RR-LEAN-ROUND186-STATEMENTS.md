# Round 186 statements

All in `lean/refine/`, namespace `AspisRR.Round186`. Model theorems only; axioms propext, Classical.choice, Quot.sound (audit: `AspisRR186Audit.lean`).

## Closing results

- `view_reference_fresh_target` (`AspisRR186Closure.lean:289`): for every `post : Reply -> Reply -> Program Bytes State O` and all `W Q : Nat`, `Round185.ViewReferenceFreshTarget post W Q`, i.e. the mean over coins, injective salts and eligible labels of the honest-pair lazy law of `markedViewReference` is at most `threeTerm W Q`. No premise.
- `interleaved_kernel` (`Closure:295`): `InterleavedKernelTarget O iv W Q` for all `O iv W Q`. No premise.
- `terminal_mass_bound` (`AspisRR186End.lean:22`): for `f : Input`, `D`, `iv`, `W` and the premise `windows : forall coins H, distinctW (eval H (twoCallProgram tape (fun l r => capture (endSuffix f D l r)))).2.1 <= W`, `averageMass (fun coins => campaign coins f D) (fun _ => chargedTerminal D iv Fixed.Q) <= threeTerm W Fixed.Q`. The first-read budget `Fixed.Q` is proved (`end_program_budget`).
- `round186_END` (`End:44`): `Round171.round168_END` with the terminal charge left as `mass (T coins D) (chargedTerminal D 0 Fixed.Q)`.
- `average_END_terminal_substituted` (`End:79`): the honest-coin average of `round186_END` with that mass replaced by `threeTerm W Fixed.Q`; premises: `windows` for `endSuffix (acceptedInput D) D`, `OutsideTarget` per tape with `eps_outside`.

## Item 3 (trees first)

- `treeSize`, `childValsT`, `childList` (`AspisRR186Trees.lean:20,39,45`); `child_vals_log` (73): `childValsT tree (log tree s) = childList tree s`. `child_guards_log` (Trees): the K-level `childGuards sigma b K n i` is `childValsT (perfect n i)` of the indexed log.
- `salt_guards_eq`, `dangerL`, `danger_eq` (`AspisRR186Reorder.lean:96`): at a staged completion with injective salt, `dangerL` on the pair tree log is `fullDanger`.
- `treeProg`, `treeFirst`, `tree_prog_eval`, `refParts`, `markedParts`, `firstScore`, `honest_score_eq` (`Reorder:167`): `markedViewReference` at the honest-pair view equals `firstScore` at the trees-first view, at every completion.
- `trees_first` (`AspisRR186First.lean:20`), `trees_first_samples` (68): marked honest-pair lazy law = lazy law of the trees-first program = product mean over the two tree samples, public run from the empty table.

## Item 4 (coordinates)

- `MP`, `Uni`, `mp_comp`, `mp_fst`, `mp_snd`, `mp_map`, `uni_comp`, `uni_coordinate`, `uni_seed` (`AspisRR186Full.lean:17-66`).
- `FullTree`, `projS`, `mean_proj` (`Full:107`): `mean (fun x : FullTree tree => f (projS a t tree x)) = mean f`.
- `staged_leaf_get` (`Full:159`): under injective salt, the staged table at a fixed leaf address is the eligible label for positions `2 <= p < L` and absent for `p < 2`.
- `child_proj` (`Full:212`), `child_pos_uniform` (`Full:275`), `uni_saltList` (`Full:319`).
- `guards_length`, `guards_pos_uniform` (`AspisRR186Kernel.lean:85`): the guard list has length 1,048,574 and each position is a uniform coordinate on the carrier `X tree` (coins, salt vector, labels, one full-tree sample per honest tree), for any `tree` with `internal tree = 262143`.
- `danger_x_iff`, `kernel_X` (`Kernel:188`): `mean_x lazyMean (budgetReference Q W [] p) base (indicator of: Injective salt and a query hits dangerX) <= threeTerm W Q`, for any program `p` and base cache.

## Item 5 (assembly)

- `dangerT`, `sampleViewT`, `refPartsT`, `MF` (`AspisRR186Target.lean:35-75`): the target integrand for a general tree shape; `trees_first_cached`, `target_eq_MF` (127): the target equals `MF (perfect 18 0)`.
- `danger_pack_iff` (`Target:207`): for a node-shaped tree and the samples determined by full-carrier points and roots, `dangerT` is `dangerX`.
- `scoreV`, `absScore`, `score_le_abs` (`Closure:38`), `inner_bound` (74), `assembly` (169): `MF T post Q W <= threeTerm W Q` for `T = node l r` with `internal T = 262143` and leaf indices below `L`; `perfect18_node`, `perfect18_internal`, `perfect18_leaves`.

Hypotheses: displayed only. Status: target not yet established.
