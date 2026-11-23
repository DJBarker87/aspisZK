Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment `genN` (round 196's `RR_end_collision_partition_N_average`, whose `terminal` premise is the mass of `Round170.chargedTerminal` at `N` calls, at most `threeTermN`).
Terminal-arm target: NOT proved. This round charges `TouchLab` (item 1), settles the salt-collision branch (item 2) and proves the seed-and-salt half of guard freshness (item 3). The child-value half of item 3, the trees-first reorder (item 4), `terminal_N` and its plug were not reached. The `terminal` premise stays a premise.

# Round 199

Three new modules in `lean/refine/` (`AspisRR199Touch`, `AspisRR199Collide`, `AspisRR199Guard`); no earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries. The only budget used is a bound `Q` (per call `Qv m`) on the number of log entries, of every origin, before call `m`, valid for every oracle and tape: the premise of round 195's `arms_bound` and round 196's `average_outside`. No counterexample was found; every requested statement was proved as worded, except that the charge of item 1 carries the seed-guess term as well (below). Status: target not yet established.

## Item 1: the charge of `TouchLab`

`AspisRR199Touch.lean`. Notation: `KK = 262144`, `tauEquiv n tau` gives the `n * KK` salts, `Kl tau H lb` is round 198's staged oracle, `TouchLab C tau H m lb` is round 198's event (Fresh:105): some entry of the view before call `m`, of any origin, has as input `LA ((tau m).2 p)` with `2 <= p`.

- `touch_mass` (Touch:489): for every `C : CampN n`, decoder, background oracle `H`, call `m` and `Q` with `budget : forall H' t, (viewN t H' C m).1.length <= Q`,
  `mean_tau mean_lb [GoodTape n (tapeOf tau) /\ Injective (tauEquiv n tau).2 /\ TouchLab C tau H m lb] <= (Q + Q * 262142) / 2^256`.
  `touch_fixed_lb` (Touch:442) is the same for fixed labels, with the mean over the coordinates of the tape only.
- `touch_any` (Touch:503): with per-call budgets `Qv`, the event `exists m, TouchLab` has mass at most `sum_m (Qv m + Qv m * 262142) / 2^256`; `touch_any_flat` (Touch:562) is the same on round 197's flat label carrier `Fin (Bc n) -> State` and the staged oracle `Kst tau labels H`.

How it is proved, and why every origin is covered at once. The coordinate of call `m` is replaced by `cstar tau m`, chosen by Hilbert choice from a predicate that mentions only the other coordinates (`Pm`, `cstar_update`), so that the replaced tape and salts are still distinct. The reference oracle `Rref` answers the derivation addresses and hidden leaf addresses of call `m` as the background oracle and carries zero labels in block `m`; the reference view `Wst` is the view before call `m` under it, and does not depend on `tau m` (`Wst_update`). `Kst_ref` (Touch:302): at every address that is not a derivation or hidden leaf address of call `m`, the staged oracle equals the reference oracle, for distinct seeds and injective salts. `touch_to_ref` (Touch:391): on distinct seeds and injective salts, `TouchLab` implies that `Wst` contains a derivation or hidden leaf address of call `m`. Given the fixed list `Wst` of at most `Q` entries, the uniform coordinate of call `m` makes one of them a derivation address (seed guess, `slice_guess`) or a hidden leaf address `LA (w p)`, `p >= 2` (`hid_guess` (Touch:48), 262142 positions) with mass at most `(Q + 262142 Q) / 2^256` (`coord_guess`, Touch:124); the swap is round 193's `mean_split_coord`. No frame separation of tree-node, semantic-row or challenge addresses from `LA` is needed: those entries are in `Wst` and are charged like every other entry.

The charge differs from the shape asked for in one term: `(Q + 262142 Q)` carries `Q / 2^256`, the seed-guess part. It is needed: an entry that is a derivation address of call `m` (a seed guess) returns the salt, and a later read of `LA` of that salt is a touch. It is the same shape as round 195's arm A on `What`; it is not subtracted from round 195's term, so the table below is conservative.

Charging table (rows concerning the `N`-call terminal arm; each charged once):

| Term | Event | Source | Status |
|---|---|---|---|
| `C(n,2) / 2^256` | two calls draw the same seed | round 196, `seeds_not_injective` | existing |
| `sum_m (Qv m + 262144 Qv m) / 2^256` | derivation address or salt leaf of call `m` read by the adversary before call `m` (`Outside2`) | round 196, `average_outside` | existing |
| `Round159.collisionEps Q` | compression collision | round 159, consumer premise | existing; covers the non-injective salt branch (item 2), coefficient zero added |
| `sum_m (Qv m + 262142 Qv m) / 2^256` | `TouchLab`: a read of any origin before call `m` is a hidden leaf address of call `m` | this round, `touch_any` | NEW row, added once; not yet attached to a consumer |

What item 1 does not establish: the row is not yet attached to `terminal_eligible_window` or first-bad domination (not proved for `genN`); the staged law of round 198 is not connected to `chargedTerminal`.

## Item 2: the salt-collision branch

`AspisRR199Collide.lean`.

- `noninj_vals_mass` (Collide:40): `mean_tau [not Injective (tauEquiv n tau).2] <= Round160.duplicateEps (n * KK)`, that is `C(n * 262144, 2) / card State`, round 166's birthday bound transported through `tauEquiv`. Standalone bound only.
- `phased_sampler_mem` (Collide:68): in the phased log of a campaign of `n` calls from index `k`, every derivation address `deriveN t a i` with `k <= a < k + n` is read, with its answer. (`CampN n` has exactly `n` calls.)
- `salt_noninj_collision` (Collide:95), the inclusion: for `tau` with `GoodTape n (tapeOf tau)` and `not Injective (tauEquiv n tau).2`, every `H`, `iv`, `Q`, decoder and campaign, if `firstReads emptyTable (eval (Ktau H tau) (erase (genN (tapeOf tau) C D))).1 <= Q` (the consumer's own first-read budget) then `Round56.Collision iv Q (run (Ktau H tau) (genN (tapeOf tau) C D))`. Proof: round 170's `noninjective_answers_included` with the `n * 262144` derivation addresses of `addrFin`, all issued by the samplers, and the answers equal to the salt vector (`Ktau_at`).
- `noninj_in_collision_mean` (Collide:120): under the consumer's budget premise (for every injective seed vector and every oracle), `mean_tau [GoodTape /\ not Injective salts] <= mean_t [if GoodTape (extTape t) then mass (genN (extTape t) C D) (Collision iv Q) else 0]`. Proof: `lazy_le_add` with the constant 1, the lazy law of `Collision` and `lazyMean_bound` for the complement, using `salt_noninj_collision` at every `H`.
- `staged_split` (Collide:167): for every event `Ev`, the mass of `Ev` averaged over the tapes with distinct seeds is at most the averaged `Collision` mass plus the injective branch of round 198's `average_mass_staged` (`GoodTape /\ Injective` as a case of the indicator, mean over `labels` of `lazyMean (materialize (genN ..)) (stagedTau tau labels)`).

Answer to the question of the brief: round 170's compression collision term ALREADY COVERS the salt collision. The inclusion above shows the event is a subset of the existing `Collision` event of the same experiment, so no new term is added to the charging table. The standalone value `C(n * 262144, 2) / card State` is recorded as the birthday bound for the event itself and is not summed in addition.

Round 198 hypothesis: the theorems `staged_call_block`, `Kst_block_agree`, `view_ref`, `fresh_labels` and `fresh_labels_flat` keep their statements, with `Injective (tauEquiv n tau).2` as a hypothesis (earlier files are not edited). Before: they are stated for injective salts only. After: the inj-free statement for an event is `staged_split`, in which injectivity is a case of the indicator; the non-injective case is charged inside `Collision`; the quantifiers, carrier and conclusion of the injective case are those of round 198. Round 199's own theorems carry `Injective` inside the event, not as a hypothesis. Caveat on satisfiability: for `n * 262144 > card State` no coordinate is injective, so the injective branch is empty and the non-injective branch, inside `Collision`, carries all the mass; the statements remain true.

## Item 3: guard freshness (seed and salt half)

`AspisRR199Guard.lean`. `Hit C tau H m lb` (Guard:38): some entry of the view before call `m`, of any origin, has as input a derivation address or a hidden leaf address of call `m` (`TouchLab` implies `Hit`, `touch_hit`).

- `view_ref_coord` (Guard:54): on distinct seeds and injective salts, if `not Hit` then `viewN (tapeOf tau) (Kl tau H lb) C m = Wst C H m tau lb`; the reference view depends neither on `tau m` nor on `lb m` (`Wst_update`, `Wst_update_lb`).
- `fresh_coord` (Guard:194): for every `G >= 0` of the view and a coordinate, `mean_tau [GoodTape /\ Injective /\ not Hit] G (view) (tau m) <= mean_tau mean_c G (Wst) c`: on the event that the view has not read the derivation or hidden leaf addresses of call `m`, the seed and the `262144` salts of call `m` are uniform and independent of it.
- `fresh_coord_labels` (Guard:217): the same jointly for the coordinate and the label block `lb m`, with `mean_c mean_b G (Wst) c b`.
- `hit_to_ref` (Guard:90), `hit_fixed_lb` (Guard:135), `hit_mass` (Guard:178): `Hit` has mass at most `(Q + 262142 Q) / 2^256` on distinct seeds and injective salts, the same term as `touch_mass`, so the freshness events are charged by the table row of item 1, once.

What item 3 does not establish: freshness of the child values of the honest tree, the other half of the guard list of `kernel_XN`. They are answers of the background oracle at tree-node addresses; the two-stage law of round 198 pre-samples only the derivation answers and the hidden leaf labels, so a node answer is uniform given the view only after a third pre-sampling stage at the node addresses (determined by the labels), valid off a collision of node inputs, which is charged to `Collision`. That stage, the trees-first reorder onto `XN n tree` (item 4), `terminal_eligible_window` and first-bad domination for `genN` are open.

## Item 4 and beyond (NOT proved; where this round stopped)

The trees-first reorder for `n` calls, the identification of the staged carrier with round 197's `XN n tree`, `terminal_N` and its plug into `RR_end_collision_partition_N_average` were not attempted. The next deliverable: the third pre-sampling stage at the node addresses of call `m` on the no-collision event, then the child-value freshness, then `terminal_eligible_window` for `genN` using `staged_call_block`, `touch_any` and `fresh_coord_labels`.

Hypotheses of the new theorems: for item 1 and item 3, `GoodTape n (tapeOf tau)` and injectivity of `(tauEquiv n tau).2` inside the indicator (charged by round 196's seed term and by item 2), and the view-length budget `Q` (or `Qv m`); for item 2, the consumer's first-read budget `firstReads ... <= Q` for the pre-sampled oracle (round 196's `budget` premise). The decoder is arbitrary throughout. None restricts the adversary.

## Receipts

Receipts are in `RR-LEAN-ROUND199-RECEIPTS.json` (search path in `RR-LEAN-ROUND199-LEAN-PATH.txt`). Accepted attempts: `rr-r199-Touch-a2` (check, exit 0), `rr-r199-Collide-a1` (check, exit 0), `rr-r199-Guard-a1` (check, exit 0); each with swap 0 and cgroup caps MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Emissions of unchanged sources, needed because the objects were not present: `rr-r199-Fresh-emit1` (the round 198 source of `AspisRR198Fresh`, whose check is round 198's `Fresh-a7`) and `rr-r199-Touch-emit1` (the source of `Touch-a2`). Replaced attempt (no result claimed): `Touch-a1` (exit 1: one arithmetic side goal, one unification depth in a finite union, one simp without progress; each repaired in `a2`). `#print axioms` for every theorem of the three modules: `[propext, Classical.choice, Quot.sound]` (`sampler_pair_mem`: `[propext, Quot.sound]`). Imports are earlier rounds' emitted objects, reused, not recompiled.

## Obligation list after round 199

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls OPEN; reduced: kernel and guard marginals for `n` trees DONE (`kernel_XN`); interleaved phase law, two-stage pre-sampling, label freshness DONE (round 198); `TouchLab` charged DONE (`touch_any`, new table row); salt-collision branch DONE, inside `Collision` (`salt_noninj_collision`, `staged_split`); seed-and-salt freshness DONE (`fresh_coord_labels`); open: child-value (node-answer) freshness and the third pre-sampling stage, `terminal_eligible_window` and first-bad domination for `genN`, the trees-first reorder onto `XN n tree`, then the mechanical restatements.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 196; the `terminal` premise of `RR_end_collision_partition_N_average` OPEN; FreshKS at `N * 786,507 + Q_H` OPEN.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
