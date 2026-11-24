Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the round 196 `genN`.
Terminal-arm target: for ONE submitted forgery after `n` observed payments the bound is proved as a model theorem (`RR_end_N_comp_G_ev`, round 224). For a campaign of `k` submitted proofs it is NOT established. Round 225 proves the black-box union of `k` such experiments over one oracle (`RR_campaign_blackbox_ev`), and shows by closed-form arithmetic that the sum of the round 224 bounds exceeds the contract's `(Q_H + k)` units for `k >= 2` at small `Q_H`; the white-box composition that would charge the shared events once is not done. The realisation of `hcomp` is not delivered. Status: target not yet established.

# Round 225

One new module, `AspisRR225Union.lean`, and one object emission of the unchanged round 224 module `AspisRR224Routes.lean` (its object was absent). No earlier file is edited; no earlier premise or theorem is changed. `origin/future-version` was merged before compiling.

## Where the round stopped

Item 1 is delivered in its black-box form: the union theorem, the exact per-submission charge it gives, the sizes at the four requested points, and the finding that this route cannot give the contract's campaign figure. The white-box composition (shared collision, hit and domain events charged once over one campaign log, earlier verifier passes charged by their per-pass weight) is not started. Item 2 is not delivered. Item 3 is delivered below as a table.

## Item 1: the campaign composition

### What is proved (`AspisRR225Union.lean`)

* `jointRec P k` (`:37`) runs the programs `P 0, ..., P (k-1)` in sequence against one lazily sampled table and records each run's view. `joint_eval2` (`:43`), `joint_get` (`:51`), `joint_length` (`:56`): under every oracle `H` the `i`-th recorded view is `eval H (P i)`.
* `campRRMass P k` (`:64`): the mass, over one extractor-coin vector and the shared table, of "some `i < k` has `WinRR` on the `i`-th run".
* `campRRMass_le_sum` (`:68`): `campRRMass P k <= sum_{i<k} weakMass (P i)`, for ANY family of `k` programs. This is a union bound; it says nothing about how the family arises.
* `endBound n Q_H Qv c` (`:113`): the right-hand side of `RR_end_N_comp_G_ev`, written once.
* `RR_campaign_blackbox_ev` (`:124`): for a family `C : Nat -> CampN n` and, for each `i < k`, the premises of `RR_end_N_comp_G_ev` (`viewBudget`, `AdvBudgetN (C i) (Q_H i)`, `CampComp J (C i) 0 (c i)` for every `J`),
  `mean_t campRRMass (fun i => erase (genN (extTape t) (C i) D)) k <= sum_{i<k} endBound n (Q_H i) (Qv i) (c i)`.
  The mean is over every `t : Fin n -> State`, as in round 224. No proposition constrains what any adversary submits or queries; the premises are the read-count and compression budgets of round 224.
* `bbUnits` (`:150`), `bbUnits_closed` (`:153`), `bb_k1` (`:164`), `bb_exceeds_k2` (`:177`), `bb_exceeds_q0` (`:169`), `bb_exceeds_q40` (`:173`): the dominant terms of the sum, in units of `2^-100`, in closed form, and three compiled inequalities.

### How a campaign enters, and what that step is

A campaign adversary that submits `k` proofs, seeing each verdict, gives `k` prefix adversaries `C i : CampN n`: the `i`-th is the campaign up to its `i`-th submission, with the earlier verifier passes run inside its own submitted program (as RR-KS's `pre` does). In `genN` the reads of that program are adversary-origin reads, so each earlier verifier read is counted in `Q_H i` and charged at `capMax` by round 224's first bracket. With `V` the reads of one verifier pass and `Q` the adversary's own reads, the budget of prefix `i` is `Q_H i = Q + V i`; the verifier-pass bound used in RR-KS (round 4) is `V = 1111`.

Not proved in this round: (a) the bridge from a campaign adversary to the prefix family and its budgets (the analogue of RR-KS's `camp_get`, `camp_prefix`, for the `genN` experiment); (b) a campaign experiment on `genN` with several submissions as a primary definition. `campRRMass` of the prefix family is the campaign win mass only under (a), which is open. The model `CampN n` has all `n` honest calls before the single `submit`; payments made after an earlier submission are not expressed by a prefix of this shape. Both are scope limits of this black-box route, to be settled by the white-box experiment.

### The exact per-submission charge (route `ev`, present node address)

Submission `i` (0-based) is charged `endBound n (Q + V i) Qv (c + i C_V)`. Its first bracket is `ksEpsG (traceLenN n + Q + V i) (Q + V i) mu` with `mu = shiftEps (traceLenN n + Q + V i + 1111)`; by `ksEpsG_le_units` (round 224) this is at most `kappa(.) + ((Q + V i) * 9063/320000 + 0.15068 + 2^-26 + 2^-354 + (.) 2^-116 + mu 2^100)` units. So each earlier verifier pass costs `V * 9063/320000 = 31.47` units in every later submission (arithmetic at the proved upper bound of `capMax`), plus the fixed `0.15068`; the adversary's own reads enter in every prefix. The route `sep` differs from `ev` only in `mu = 0`; its dominant terms are identical. Terms other than those named are collision-type terms of the table of round 224 (at most about `1e-20` units each at the scales below, quadratic or linear in the read count) and are not carried.

### Sizes, units of `2^-100` (arithmetic, not Lean, except where a theorem is named)

The dominant sum is `bbUnits k Q V + k 2^-26` (the last term is the `2^-126` term of each submission) with `V = 1111`; `bbUnits_closed` gives `k Q c1 + V c1 k (k-1)/2 + k * 0.15068` with `c1 = 9063/320000`. The compared quantity is the contract's `(Q_H + k)` units, `t` = the adversary's hash invocations plus one per submitted proof, not redefined; `Q_H` is `Q`.

| `(n, k, Q_H)` | black-box sum | contract `Q_H + k` | ratio | per submission (sum / `k`) |
|---|---|---|---|---|
| `(1, 1, 0)` | 0.15068 | 1 | 0.15 | 0.15068 |
| `(1000, 1, 0)` | 0.15068 | 1 | 0.15 | 0.15068 |
| `(1000, 2^20, 0)` | 1.7298e13 | 1,048,576 | 1.65e7 | 1.65e7 |
| `(1000, 2^20, 2^40)` | 3.2670e16 | 1.0995e12 | 2.97e4 | 3.12e10 |

At `k = 1` the sum is round 224's single-submission figure (`bb_k1`). The compiled inequalities: `bb_exceeds_k2` (`k = 2`, `Q = 0`: the dominant terms exceed `Q + k`), `bb_exceeds_q0` (`k = 2^20`, `Q = 0`), `bb_exceeds_q40` (`k = 2^20`, `Q = 2^40`). They are statements about the proved upper-bound expression with `capMax` at its proved upper value; no lower bound of `capMax` is used, so they describe the size of the bound this route proves, not of any attack. Largest `k` with `bbUnits + k 2^-26 <= Q + k` (exact search, `k < 5000`): 1 at `Q = 0`; 34 at `Q = 2^20`; 35 at `Q = 2^40` and `2^60`.

### Comparison with `campaign_D4_sep`

`campaign_D4_sep` (RR-KS round 9, `AspisRRKS9Campaign.lean`) is for the knowledge-soundness campaign without observed payments, under `NodeSep`, and its per-submission term is 0.152 units (`campaign_sep_bound`: `(0.03 Q + 0.152 k + 0.1)` units, below `Q + k` for every `k >= 1`). `campaign_sep_bound` at the same `(k, Q)` gives 1.59e5 at `(2^20, 0)` and 3.30e10 at `(2^20, 2^40)`, against 1.7e13 and 3.3e16 for the black-box sum. The difference is how the earlier verifier passes are counted: `campaign_D4_sep` weighs their reads 0 (they are verifier-origin, rejected by the decoder under `NodeSep`) and charges collision, hit and domain events once over the whole log, while the black-box route counts every embedded verifier read as an adversary read at `capMax` in every later prefix and charges the adversary's own reads once per prefix. A white-box RR campaign would inherit the RR-KS figures: 0.152 per submission under `sep`; under `ev` the RR-KS proved figure of 25.8 units per pass (round 5) and an arithmetic estimate near 2.6 to 2.7 (round 7). No such RR statement is proved here.

### Corrected statement

The requested form "campaign bound from `RR_end_N_comp_G` by a union over the `k` submissions, each submission's hash work counted once" is true only with the budgets of each prefix as its premise, and then the adversary's own reads and each earlier verifier pass are counted once PER PREFIX; counting each once over the campaign needs the white-box experiment. The black-box bound does not give `(Q_H + k)/2^100` for `k >= 2` at small `Q_H`.

## Item 2: the realisation of `hcomp`

Not delivered; nothing is compiled for it. What was read: `RefBudget C D Q W` (`AspisRR211Fresh.lean:34`) quantifies over every root vector `rho` and every oracle `J` and bounds `refProg rho D n (...)`, a program whose honest-call replies are functions of `rho`, not replies of a `genN` run; `refBudget_of_comp` (round 214) bounds those logs through `CampComp J C 0 c`, whose `call` case is `forall r, CampComp J (f r) u c`. A compression-call count on the adversary-origin reads of the runs of `genN` controls only the replies those runs produce. Passing from that count to `hcomp` needs, for every `(rho, J)`, a tape and an oracle whose run presents the adversary with the reply used by the reference run, which is round 213's unproved realisation. No counterexample to the implication is compiled either: one would need a reply the honest prover never returns and a proof of that fact for the round 196 code. The budget stays `hcomp` as stated in round 214. The next deliverable for this item: the realisation lemma for `(rho, J)` (programmed oracle at the root node addresses, tape avoiding the finite set of reference reads), or a compiled reply that no honest run returns.

## Item 3: obligations 1 to 15 after round 225

| # | statement | theorem | remaining premise | status |
|---|---|---|---|---|
| 1 | event definitions, terminal-only consumer, disjoint collision accounting | round 165 and later, retained | none beyond model | DONE (model) |
| 2 | occurrence and first-definer transports | retained | operational model | DONE (conditional operational model) |
| 3 | historical union and checked-candidate binding | retained | real attachment | DONE (conditional model); real attachment open |
| 4 | terminal-only recovery and accepted-reuse binding | retained | accepted conditional model | DONE (accepted conditional model) |
| 5 | prior-cut coverage | retained | `Available'` scope | DONE to `Available'` scope |
| 6 | raw carrier, folded pullback, duplicate treatment | retained | conditional model | DONE (conditional model) |
| 7 | `m <= 264 k` and `k <= 1` | retained | honest-source and wallet attachment | DONE (conditional model); attachment open |
| 8 | trees-first reorder, public erasure, coordinate marginals | retained | real-program attachment | DONE (model, fixture campaign); attachment open |
| 9 | terminal-arm mass bound for `N` calls, one submission | `RR_end_N_comp_G_ev`, `RR_end_N_comp_G_sep` (round 224) | `hcomp` (all oracles and replies) not related to the real run (item 2); `sep` needs `NodeSepModel` | DONE (model) for one submission; realisation open. Campaigns: black-box union `RR_campaign_blackbox_ev` (round 225), exceeds `Q_H + k` units for `k >= 2` at small `Q_H`; white-box open |
| 10 | accepted END, one Collision charge; seed and touch outside Collision | retained | none | DONE (accepted END, model scope) |
| 11 | `OutsideTarget` / average outside | `average_outside_target` with `C(n,2)/2^256` | adversary-only form of the constant | DONE for every `n` (model); adversary-only form open |
| 12 | `InterleavedKernelTarget` | `interleaved_kernel` | none | DONE (model) |
| 13 | FreshKS term for `N` calls | `mean_freshKS_N_G` (round 224) | node-format route `sep` needs the item-29 format | DONE (model) on route `ev` |
| 14 | honest-run classification, first-read budget, fresh-salt inventory for `N` calls | round 203 (first-read budget), `RoundSalt.RR_end_N_of_fresh_inventory` as used by `RR_end_N_composed_G` | inventory of the real code | DONE (model) as used; real attachment open |
| 15 | attachment: model derivation address versus real hash inputs (attempt binding, mask nonce, several attempts per call) | none | the real-run END over `CampaignShape3` / `genR3` (RR-SALT) | OPEN |

Items 1 to 8, 10 and 12 are as after round 186; 11 as after round 196; 14 as after round 191 with the later closures of the first-read budget (round 203) and the inventory as named above.

## Hypotheses

* `campRRMass_le_sum`, `joint_*`: none.
* `RR_campaign_blackbox_ev`: for each `i < k` the three premises of `RR_end_N_comp_G_ev` (`viewBudget`, `AdvBudgetN`, `hcomp`). They are budgets: read count and compression calls, quantified as in round 224.
* `bb_*`: none (rational arithmetic).
* No `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`. The module has no `set_option` other than `autoImplicit false`. Raised limits: none. The compiler reports three deprecation warnings (`if_pos`, `if_neg`).

## Receipts

`RR-LEAN-ROUND225-RECEIPTS.json`; search path `RR-LEAN-ROUND225-LEAN-PATH.txt`. Both compiles: exit 0, swap 0, cgroup MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, peak RSS about 4.8 GiB, wall time 4.7 seconds; `#print axioms` of every theorem is `[propext, Classical.choice, Quot.sound]` or a subset. Development attempts not cited: `rr-r225-Union-a1` (an unknown `mean_mono` qualifier) and `rr-r225-Union-a2` (identical but for added `#print axioms` lines, recompiled as `a3`); no memory kill. Reused: every import outside this round.

The size figures are exact rational arithmetic in a helper script from the definitions of `bbUnits` and the constants of round 224; they are not Lean theorems except where a theorem is named.

## Obligation list after round 225

1. to 8. as after round 186.
9. one submission: `RR_end_N_comp_G_ev` (model); campaign: black-box union `RR_campaign_blackbox_ev`, which exceeds the contract's figure for `k >= 2` at small `Q_H`; white-box composition and the realisation of `hcomp` open.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 224.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
