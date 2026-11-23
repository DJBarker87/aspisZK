# RR-SALT round 5: the main chain's components classified against the real run `genR2`; a premise of the generic END theorem that `genR2` does not meet

Status: target not yet established. Redirect resistance of observed proofs: not established.

Pin of record for the wallet and client source: 881b95545d0. The four files quoted by this lane (`crates/aspis-prover/src/state_only_entropy.rs`, `crates/aspis-r1-cost-probe/src/prover.rs`, `crates/aspis-r1-cost-probe/src/RealR1_publication.rs`, `crates/aspis-core/src/r0/prover.rs`) are byte-identical between 5ab5e512c1f and 881b95545d0 (`git diff --stat 5ab5e512c1f 881b95545d0 -- <those four paths>` prints nothing), so the quotes and line numbers of round 4 stand.

## What was proved, what stays open

Deliverable (1), the table, is done and is mechanical: `AspisRRSalt5Audit` walks the statement and the proof term of `AspisRR.Round214.RR_end_N_comp` through every project declaration it uses and classifies each declaration by what its STATEMENT reaches. The table is `RR-SALT-ROUND5-TABLE.tsv` (one row per declaration, module, kind, class, census numerals).

Deliverable (2) is NOT done. The generic END theorem `Round170.RR_end_collision_partition` (class GC, generic in the program) cannot be instantiated for `genR2` as stated: its premise `forall H, Round75.samplerReads H T = Q_S` names one number `Q_S` for every oracle, and that premise is false for `genR2` (compiled counterexample, `samplerReads_not_constant'`). The corrected premise is `samplerReads H T <= Q_S`; it is carried as an equality by about 55 modules of rounds 75 to 170 (list below), none of which is re-derived here. No genR2 instance of the main chain was assembled.

Deliverable (3) is not done beyond the list below.

Where this round stopped: after (1) and the counterexample that blocks (2) at its first step.

## Obligation note

This advances RR obligation 15 (transport from the real per-attempt derivation to the model): it replaces "relabelling to `genN`" (false, round 4) by a classification of what the main chain uses, and it finds a second place where `genN`'s fixed census is built into a generic-looking theorem (the exact sampler count). It does not advance obligations 13 and 14 and closes nothing.

## Item 1: the table

Classes, by the statement of the declaration (for a definition: its type and value), through project definitions:
* S: the statement reaches the honest code or the experiment of the model, one of `genN`, `callCodeN`, `callRunsN`, `saltsN`, `sampleN`, `baseN`, `deriveN`, `inputsN`. Specific to `genN`.
* GC: no such constant, but a census constant (`leaves`, `hiddenPerCall`, `guardsPerCall`, `firstReadsPerCall`, `traceLenPerCall`, `KK`, `Bc`, `Gc`, `Sc`, `Qc`, `QSc`, `QN`, `traceLenN`) or one of the numerals 262144, 262142, 262143, 262145, 524287, 524288. Generic in the program; its figures are those of the height-18 tree with two openings and need the real census when used.
* G: neither. Generic in the program and in the census.
A proof term is traversed only to find the declarations it uses; it does not make a theorem S. Class G or GC is a property of the statement, not a claim that the premises of the statement are met by `genR2` (see item 2).

Closure of `RR_end_N_comp`: 3,401 project declarations, 2,150 after dropping compiler auxiliaries. Within rounds 191 to 214 (modules `AspisRR191` to `AspisRR214`, `AspisRR196_*`), RR-KS 1 (`AspisRRKS1*`) and RR-SALT (`AspisRRSalt*`), by kind and class:

| kind | G | GC | S |
|---|---|---|---|
| theorem | 192 | 64 | 224 |
| def | 160 | 57 | 106 |

(constructors 14 and inductives 5, all G.) So 256 of 480 theorems in scope do not mention the honest code of `genN` (192 of them also free of the census), and 224 do.

The components named by the composition, with the class from the table:

| declaration | module | class |
|---|---|---|
| `Round214.RR_end_N_comp` | `AspisRR214Comp` | S (`genN`, 262142, 262143, 262144) |
| `Round214.refBudget_of_comp`, `ref_comp`, `postRef_comp` | `AspisRR214Comp` | G |
| `Round212.RR_end_N_composed` | `AspisRR212Composed` | S |
| `RoundSalt.RR_end_N_of_fresh_inventory`, `fresh_salt_inventoryN` | `AspisRRSaltInventory` | S |
| `RoundKS1.mean_freshKS_N` (and `freshKS_N_pointwise`, `gen_run_view_N`, `prodN_eval`, `prodN_length`) | `AspisRRKS1Prover` | S |
| `Round211.freshChainBound_of_budget`, `chain_pointwise` | `AspisRR211Fresh` | S |
| `Round211.chain_le_ref` | `AspisRR211Chain` | S |
| `Round207.RR_end_N_of_fresh`, `terminal_average_N` | `AspisRR207Terminal` | S |
| `Round207.RR_end_collision_partition_N_average_term` | `AspisRR207Plug` | S |
| `Round206.nonfresh_chain_total` | `AspisRR206Chain` | S |
| `Round203.genN_budget`, `budgetN_of_adv`, `honest_runsN`, `charged_terminal_domination_N_adv`, `staged_fb_le_split` | `AspisRR203*` | S |
| `Round196.RR_end_collision_partition_N` | `AspisRR196_191End` | S |
| `Round196.saved_exactN`, `sampler_total_N`, `arms_bound` | `AspisRR196_*` | S |
| `Round195.lazyMean_family_bound` | `AspisRR195Family` | G |
| `Round170.RR_end_collision_partition` | `AspisRR170End` | GC (262144) |
| `Round165.TerminalOnly.residual_bound_one` | `AspisRR165TerminalEnd` | GC |
| `Round170.duplicate_included_collision` | `AspisRR170Collision` | G |
| `Round159.collision_target`, `collisionEps_eq_kappa` | `AspisRR159Collision` | G |

Reading of the table. The terminal-arm material of rounds 196 to 211 (staged sampling of labels, hit and touch arms, node-hit, alias, leaf and node terms, the fresh chain, the reference run's relation to the real run) is S throughout: it is stated for `genN`'s tree of height 18, its two openings and its 262,145 sampler reads per call. The generic part is the shell of the argument: the END partition of rounds 75 to 170 (G or GC), the lazy-oracle family bound (G), the collision targets (G), and the compression-budget bookkeeping of round 214 (G). The model's published code `Round163Core.publishedCode` is itself specific (two openings of one tree).

## Item 2: the premise `samplerReads H T = Q_S` (the finding)

`Round170.RR_end_collision_partition` takes `(∀ H, Round75.samplerReads H T = Q_S)`. For `genN` it holds exactly (`Round196.sampler_total_N`, `QSc n`). For `genR2` the number of sampler reads of a call is the length of the attempt loop's log, between 786,433 and 6,291,457 reads, and depends on the oracle through the acceptance of attempts.

Module `AspisRRSalt5Count` (namespace `AspisRR.RoundSalt5`):
* `sampler_exact_one`: for the campaign `oneCall Pr` (one honest call, then submit `Pr`), the sampler-origin count of the game of `genR2` equals the length of the sampler segment of call 0, `(eval H (sampleR P acc tape 0 0)).1.length`.
* `samplerReads_genR2_one`: `Round75.samplerReads H (genR2 P acc tape (oneCall Pr) D)` equals that length.
* `samplerReads_not_constant'`: for `accHead` (accept an attempt iff the first answer it read is 0), every public data `P`, tape, `Pr` and decoder `D`: `¬ ∃ Q_S, ∀ H, Round75.samplerReads H (genR2 P accHead tape (oneCall Pr) D) = Q_S`. The oracle that is 0 everywhere gives 786,433, a constant non-zero oracle gives 8 * 786,432 + 1 = 6,291,457 (`sampler_len_zero`, `sampler_len_const`). The existence of a non-zero state is `state_has_nonzero`, proved.

What it shows: the exact-count premise of the generic END theorem, and of the modules below, is not satisfiable by `genR2`; the statement as worded cannot be instantiated. It does not show that the generic theorem is false, and it says nothing about the security of the real run. The corrected form is `samplerReads H T <= Q_S` with `Q_S = n * 6,291,457` (sampler_count_R2 gives the bound). Its only use in the chain is the family-size bound `Round75.experiment_count` (`(family H T).card <= Q_H + Q_S + 1`), where `omega` would take the inequality; the corrected chain was not built because the equality is carried as a hypothesis through the modules of rounds 103 to 170 that mention `samplerReads` or `Q_S`: `AspisRR75SamplerCharge`, `AspisRR80Outside`, `AspisRR96MatchedSelector`, `AspisRR97RootCutAttachment`, `AspisRR98Obligation8`, `AspisRR103EarliestAttachment`, `AspisRR105EarliestPrefix`, `AspisRR106ChosenInventory`, `AspisRR107ChosenResidual`, `AspisRR110*`, `AspisRR111Inclusion`, `AspisRR113Inclusion`, `AspisRR115Inclusion`, `AspisRR116Inclusion`, `AspisRR117*`, `AspisRR119*`, `AspisRR122*`, `AspisRR123SeedGuessBound`, `AspisRR124IdealMass`, `AspisRR131HiddenQueryCounting`, `AspisRR154*`, `AspisRR155*`, `AspisRR156*`, `AspisRR157*`, `AspisRR158*`, `AspisRR159End`, `AspisRR162End`, `AspisRR163*`, `AspisRR165*`, `AspisRR170End`, `AspisRRKSDomain*` (about 55 modules). Round 5 does not claim that each is a mechanical change; the next step is to port them with the inequality (new files) and compile in dependency order.

Other generic pieces needed for a `genR2` END, none built here:
* the four structural premises (provider, law, source budget, classification): done in round 4 (`callR2_provider`, `callR2_law`, `callR2_sourceBudget`, `callR2_classified`);
* the adversary-read count and hash-call budget (`hashBudget`, `budget` of the theorem): the `genR2` analogue of `Round203.genN_budget` needs the block decomposition of the run (`Blk`, `Good`, `canon_facts`) re-done for the code `callCodeR2`; not started;
* `Round160.FreshSaltInventory` for `genR2`: addresses are the `786,432 * 8 n` real addresses of round 4; the seed-collision term is round 2's `nz_attempt_seeds_not_injective`; not started;
* `OutsideTarget` and the terminal estimate: S (item 3).

## Item 3: the S-class components, what each needs on `genR2`

By module (full names in the table; the declarations are the S theorems of the scope):
* `AspisRR196_191Fixture`, `_191Run`, `_192Shape`, `_193*`, `_194*`: `callN_*`, `sampleN_*`, `deriveN_*`, `sampler_count_game`, `sampler_total_N`, `game_blocks`, `genN_blocks`, `saved_exactN`, `canon_facts`, `viewN_congr`. Needs: the real run's analogues. Done for genR2 in rounds 3 and 4 (`sampleR_eval`, `sampler_count_R2` as a bound, `callR2_*`, `view_prefixG`, `viewG_congr`); `sampler_total_N` has NO genR2 analogue (item 2); `game_blocks`, `genN_blocks` and `canon_facts` (the canonical block decomposition) are not done and are the shared dependency of the budget, the staged-sampling and the chain modules.
* `AspisRR196_195*`, `AspisRR198*`, `AspisRR199*`: pre-sampling the oracle at the derivation addresses, staging, fresh coordinates, touch and collide arms. Needs: the address structure of attempts (round 4 locates it: `published_isAddrR`, `saltsF_stop`) and the lazy touch arm (`lazy_touch_arm2`, done); the staged law over `8 n` seeds with three families per attempt is not done.
* `AspisRR201*` to `AspisRR205*`: chain run, injection, terminal domination, budget, union, canon, lift. Needs the block decomposition above, then the same arguments with the real log shape.
* `AspisRR206*` (alias, leaf, node, nonfresh chain): Needs the value-level model of the trees (`Round163Core.publishedCode` has one tree, two openings). The real prover builds three trees of height 18 per attempt with 22 openings each and builds them before rejection; round 4 recorded that the tree-building queries of rejected attempts and the value-level use of families 0xf1 and 0x72 are not modelled. This is a model extension, not a re-proof.
* `AspisRR207*`, `AspisRR209*` to `AspisRR212`, `AspisRR214Comp`: terminal arm, composition and reference run. Needs all of the above; the reference run (`refProg`, `RefBudget`, `ref_comp`) is G and survives, `RefBudget`'s link to the terminal arm is S.
* `AspisRRKS1Prover` (`mean_freshKS_N`): S; needs the key-schedule term for the real log length (`traceLenN` replaced by the genR2 log length).
* `AspisRRSaltInventory` (`fresh_salt_inventoryN`): S; needs the real addresses (round 4's `addrR`, `published_isAddrR`) and injectivity of the `8 n` seeds.

Which of the S components are short: none was re-proved in this round. The nearest to short are `fresh_salt_inventoryN` (given `addrR` injectivity) and the budget analogue of `genN_budget` (given the block decomposition).

## Hypotheses

`samplerReads_not_constant` takes `hn : ∃ c : State, c ≠ 0`; `samplerReads_not_constant'` discharges it by `state_has_nonzero`. The audit module has no theorem. No axiom, no `sorry`, no `native_decide`, no structure field carrying a conclusion.

## What this does not establish

A bit figure, or the closure of obligation 15. The real program. That any S component transports to `genR2`. That the corrected premise `samplerReads <= Q_S` suffices for the whole chain (only the use in `Round75.experiment_count` was inspected). The classification is by statement: a class-G theorem can still be unusable for `genR2` through a premise like the one found.

## Proof hygiene and compile notes

Earlier attempts ran changed sources and are not receipts: `AspisRRSalt5Audit` a1 (a shadowed variable); `AspisRRSalt5Count` a1 to a5 (rewrites of `toAdv` after `simp`, a missing `experiment_origins` namespace, a closing `rfl` that exceeded the recursion depth, replaced by `Nat.add_zero`). The audit's output was produced by the a2 compile and is the source of the table; the audit is not rerun.

## Landing check

`review_landing.py HEAD origin/future-version`: exit status recorded in the commit message and the handoff that follow it.

## Receipts

`RR-SALT-ROUND5-RECEIPTS.json`; path-list file `RR-SALT-ROUND5-LEAN-PATH.txt`, sha256 51ec7526892c72b6fa35ad13c84b76564bf2975ceeb17d3296a30633ced5bfe7. Source revision of the compiled tree: fb1eeccc8c156126f3cee0ab53b0654da4dcdca6. Cap per compile: MemoryHigh 6 GiB, MemoryMax 8 GiB, no swap. Objects of rounds 1 to 4, of RR-LEAN (up to round 214) and of RR-KS 1 were reused by reference, from sources whose hashes equal the committed files.

| module | source sha256 | attempt | exit | wall | peak RSS (KiB) | swap |
|---|---|---|---|---|---|---|
| AspisRRSalt5Audit | a7c34178a3c486a1bff784c49b96dc92b7f28cdf6466dea9911755034c6448e7 | rr-salt-s5-audit-a2 | 0 | 0:04.81 | 4747748 | 0 |
| AspisRRSalt5Count | 645a0f2276390fc2548ef08e17602d633e052831fed9aa6b421037298b657ecd | rr-salt-s5-count-a6 | 0 | 0:27.19 | 6457556 | 0 |

`#print axioms` of `sampler_exact_one`, `samplerReads_genR2_one`, `samplerReads_not_constant`, `samplerReads_not_constant'`: `propext`, `Classical.choice`, `Quot.sound`.

Out of scope: the real program; any bit figure.
Status: target not yet established.
