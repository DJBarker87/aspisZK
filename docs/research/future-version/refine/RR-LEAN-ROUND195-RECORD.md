Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to `genN` (round 191, `RR_end_collision_partition_N`).
Terminal-arm target (the `terminal` hypothesis of `RR_end_collision_partition_N`, the mass of `Round170.chargedTerminal` at `N` calls): NOT proved. `OutsideTarget` for `N` calls: proved in the averaged form `Round154.AverageOutsideTarget` (average over the tape and the lazily sampled oracle), with the constant `sum_{m<n} Q_m * (1 + 262144) / 2^256`, where `Q_m` is a budget on the number of log entries of every origin before call `m` (`average_outside_target`, End:88). The per-tape `OutsideTarget` is not claimed.

# Round 195

Ten new modules under `lean/refine/` (`AspisRR195Family`, `Congr`, `Blocks`, `Reduce`, `Outside`, `Presample`, `Revert`, `Arms`, `End`, `Plug`); no earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries. Status: target not yet established.

## Item 1: the swap of the tape mean and the lazy oracle, and the fresh answers (proved)

`lazyMean_family_bound` (Family:87), generic in the address type `I`, answer type `A` (finite, nonempty), finite uniform index `T`, programs `p : T -> Program I A O`, tables `tab`, scores `s`:
`(forall H : I -> A, mean_tau s tau (eval (complete (tab tau) H) (p tau)) <= eps) -> mean_tau lazyMean (p tau) (tab tau) (s tau) <= eps`.
Proof: `lazy_exact_finite` (Family:46), the lazy mean equals the mean over a finite oracle on a finite address set `F` containing `addrs (p tau)` for all `tau`, of the complete evaluation; then the mean over `tau` and over the finite oracle are interchanged. This is the transport the game tree needs (round 123's `mean_lazy_comm` is for tape-independent programs). It assumes no property of the programs.

`viewN_oracle` (Congr:92), from `canon_prefix_oracle` (Congr:35) and `eval_congr_log` (Congr:25): for tapes agreeing below `m` and oracles `K`, `K'` with `K' e.1 = e.2` for every log entry `e` of `viewN tape K C m`, `viewN tape K C m = viewN tape' K' C m`. This lifts round 194's prefix invariance from a change of the tape to a change of the oracle, for every campaign.

`tauEquiv` (Presample:32), `Ktau` (Presample:69), `average_lazy_eq` (Presample:98), `average_mass_le` (Presample:127). For `n <= 256` (the derivation addresses of all calls are distinct, `deriveN_injective`), the lazy oracle is pre-sampled, for each fixed tape, at the `n * 262144` derivation addresses (`Round102.presample_distinct`); the tape and the pre-sampled answers form `n` uniform coordinates `Coord = State x (Fin 262144 -> State)`; `Ktau H tau` is the complete oracle equal to the pre-sampled answer `(tau j).2 i` at `deriveN (tapeOf tau) j i` (`Ktau_at`, Presample:73) and to the background oracle `H` elsewhere (`Ktau_off`, Presample:86). `average_mass_le`: for every event `Ev` on the observation, if for every background oracle `H` the mean over `tau` of `[Ev (run (Ktau H tau) (genN (tapeOf tau) C D))]` is at most `eps`, then `mean_t mass (genN (extTape t) C D) Ev <= eps`.

The fresh-answer statement: `Hh H tau m` (Revert:63) is `Ktau H tau` with the answers at call `m`'s derivation addresses reverted to `H`; it does not depend on coordinate `m` of `tau` (`Hh_update`, Revert:82), so `What C H tau m = viewN (tapeOf tau) (Hh H tau m) C m` (Revert:133) does not either (`What_update`, Revert:137); and `view_eq_of_no_hit` (Revert:146): if no log entry of `What C H tau m` is a derivation address of call `m` (`inD`, Revert:58), the view before call `m` under the pre-sampled oracle is `What`. So the salts of call `m` are the uniform pre-sampled coordinates, independent of the view before call `m`, off the event that an entry of that view is one of call `m`'s derivation addresses. The "hit" event counts entries of every origin (adversary, sampler, simulator), see item 3.

## Item 2: arm (B), the salt guess, and the structural reduction (proved)

`outside_reduce` (Outside:24): for every complete oracle `K`, tape, campaign `C : CampN n` and decoder `D`, `Round80.Outside2 D (run K (genN tape C D))` implies `exists m < n, exists pos < 2^18, LA (K (deriveN tape m pos)) in advEntries (viewN tape K C m)`, where `LA s = [16, treeTag C1] ++ replicate 480 0 ++ bytes s` (Reduce:26) is the address of a salted honest leaf. Reason, compiled: `saved_block` (Reduce:67) gives the call block `m` of a saved leaf, with the leaf computed from that block's history; `canon_table` (Blocks:46) gives that history's table at call `m`'s derivation addresses as the oracle's answers, so the salt of position `pos` is `K (deriveN tape m pos)`; the first read is at an index not after the honest read inside block `m`; a sampler-origin read has input width 138 or 0 against the leaf width 514 (round 192); an adversary-origin read lies in an adversary block, which cannot follow block `m` (the honest read of the leaf comes first), so it lies in the view before call `m`.

`arms_bound` (Arms:67): for `n <= 256`, background `H`, call `m` and `Q` with `forall H' t, |(viewN t H' C m).1| <= Q`:
`mean_tau [hitA tau \/ hitB tau] <= (Q + 262144 * Q) / 2^256`,
where `hitA` (Arms:60) is "an entry of `What` is a derivation address of call `m`" and `hitB` (Arms:64) is "an adversary-origin entry of `What` is `LA` of one of call `m`'s pre-sampled salts". Proof: `mean_split_coord` (round 193) on coordinate `m` (the view `What` does not depend on it), then the product over seed and salts, `slice_guess` (Arms:30) for arm A (`Q / 2^256`) and round 123's `campaign_seed_guess` for arm B (`262144 * Q / 2^256`; an address fixes at most one salt, `LA_suffix`, Reduce:32).

## Item 3: `OutsideTarget` for `N` calls, averaged (proved with the constant below)

`pointwise_outside` (End:32): for `n <= 256`, `C`, `D`, every background oracle `H` and budgets `Q m` with `forall H' t m < n, |(viewN t H' C m).1| <= Q m`: `mean_tau [Outside2 D (run (Ktau H tau) (genN (tapeOf tau) C D))] <= sum_{m : Fin n} (Q m + 262144 * Q m) / 2^256`.
`average_outside` (End:79): same premises, `mean_{t : Fin n -> State} mass (genN (extTape t) C D) (Outside2 D) <= sum_{m : Fin n} (Q m + 262144 * Q m) / 2^256`.
`average_outside_target` (End:88): the same as `Round154.AverageOutsideTarget (fun t => genN (extTape t) C D) D (sum_m (Q m + 262144 * Q m) / 2^256)`.
EXACT Outside constant: `(sum_{m<n} Q_m) * (1 + 262144) / 2^256`, with `Q_m` the budget on log entries of every origin before call `m`, valid for every oracle and tape.

Difference from the expected constant `Qa_sum * (1 + 262144) / 2^256`: `Q_m` counts the honest sampler and simulator entries of calls `0 .. m-1` as well as the adversary's entries (arm A compares the derivation addresses of call `m` with every entry of the view, because the view under the pre-sampled oracle equals `What` only if no entry, of any origin, is such an address). A lemma that no honest simulator read is a derivation address, and a count of the honest entries (at most `262145 + 524362` per call, by the provider budget), would give `Q_m = Qa_m + m * 786507` with `Qa_m` the adversary entries; neither is proved here.

`RR_end_collision_partition_N_average` (Plug:22): round 191's consumer applied unchanged to every tape `extTape t` (its `OutsideTarget` premise instantiated at the tape's own Outside mass, discharged by `le_refl`), averaged over the tape: `mean_t weakMass (erase (genN (extTape t) C D)) <= mean_t lazyMean (erase ..) emptyTable (coinScore (FreshKS (own ..))) + (Q_H + QSc n + 1111) * (C(264,22)/C(262144,22)) + eps_terminal + collisionEps Q + sum_m (Q m + 262144 * Q m) / 2^256`. Its other premises are round 191's, per tape: the honest-run classification, the first-read budget, the adversary-read budget, the fresh-salt inventory and the terminal-arm bound `mass (genN (extTape t) C D) (chargedTerminal D iv Q) <= eps_terminal`.

No counterexample to the statements of items 1 to 3 was found; no statement was corrected, apart from the constant above.

Obligation list after round 195:

1. to 8. as after round 186.
9. as after round 191. The terminal-arm mass bound for `N` calls (the `terminal` hypothesis) is OPEN.
10. as after round 186.
11. DONE (model, `n <= 256`, averaged over the tape and the lazily sampled oracle): `average_outside_target`, constant `(sum_m Q_m)(1 + 262144)/2^256` with `Q_m` the budget on entries of every origin before call `m`. OPEN: the adversary-only form (derivation addresses never read by honest simulator reads; honest entry count); `n > 256`.
12. as after round 189.
13. as after round 191. `RR_end_collision_partition_N_average` DONE conditionally on the per-tape premises; FreshKS at `N * 786,507 + Q_H` OPEN.
14. as after round 191 (honest-run classification, first-read budget and fresh-salt inventory OPEN for `N` calls).

## Hypotheses

`hn : n <= 256` (a call index fits the one salt byte; used only for the injectivity of derivation addresses, a structural bound on the number of honest calls). `budget : forall H' t m < n, |(viewN t H' C m).1| <= Q m` (a count of log entries before call `m`, valid for every oracle and tape; it bounds how many queries are made and constrains no query). Satisfiability is argued, not compiled: every path of a campaign tree ends and the answer type is finite, so the number of reads along any path is bounded by a depth that does not depend on the oracle; no theorem about particular values of `Q m` is proved here. `RR_end_collision_partition_N_average` also takes the per-tape premises of round 191 listed above. No structure carries a conclusion; no other premise is taken.

## What is not claimed

The terminal-arm mass bound; the adversary-only constant; `n > 256`; the per-tape `OutsideTarget`; FreshKS; any statement about the real program. Out of scope: the real program; any bit figure. Redirect resistance of observed proofs is not established.

## Validation and receipts

Entry revision `8dcda685a0501e5bb22ca2df2c5ab3a66e3f1a4d`; `origin/future-version` already contained in the branch. Each module compiled in the X20 environment from the committed source (hash in the receipts), `lean -j1 -M7000 -DElab.async=false`, dependency objects reused, one capped scope (8 GiB max, 6 GiB high, no swap) per compile, in dependency order. The two rows `AspisRR192Shape.lean` and `AspisRR191End.lean` are object emissions of the unchanged sources of rounds 192 and 191, which had not emitted their objects; no new result is claimed from them. For each new module the check compile and the object emission are separate runs of the same source. Receipts: `RR-LEAN-ROUND195-RECEIPTS.json`; path list `RR-LEAN-ROUND195-LEAN-PATH.txt`, sha256 `d5ea3b6cdb14b5a15f93941233eac4a1905e2461ee52dd58465a8325f8fc9ee0`. Only propext, Classical.choice and Quot.sound occur in the `#print axioms` outputs. Raised limits: none.

| Module | Attempt | Kind | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- | --- |
| `AspisRR192Shape.lean` | `rr-r195-Shape-emit` | object emission | 0 | 0:01.97 | 4638412 | 0 |
| `AspisRR191End.lean` | `rr-r195-End191-emit` | object emission | 0 | 0:01.64 | 4617280 | 0 |
| `AspisRR195Family.lean` | `rr-r195-Family-a2` | check | 0 | 0:01.62 | 4361100 | 0 |
| `AspisRR195Family.lean` | `rr-r195-Family-emit` | object emission | 0 | 0:01.64 | 4371924 | 0 |
| `AspisRR195Congr.lean` | `rr-r195-Congr-a2` | check | 0 | 0:01.75 | 4618376 | 0 |
| `AspisRR195Congr.lean` | `rr-r195-Congr-emit` | object emission | 0 | 0:01.73 | 4630772 | 0 |
| `AspisRR195Blocks.lean` | `rr-r195-Blocks-a6` | check | 0 | 0:01.71 | 4620100 | 0 |
| `AspisRR195Blocks.lean` | `rr-r195-Blocks-emit` | object emission | 0 | 0:01.69 | 4630220 | 0 |
| `AspisRR195Reduce.lean` | `rr-r195-Reduce-a3` | check | 0 | 0:01.85 | 4631660 | 0 |
| `AspisRR195Reduce.lean` | `rr-r195-Reduce-emit` | object emission | 0 | 0:01.75 | 4639588 | 0 |
| `AspisRR195Outside.lean` | `rr-r195-Outside-a2` | check | 0 | 0:02.15 | 4634440 | 0 |
| `AspisRR195Outside.lean` | `rr-r195-Outside-emit` | object emission | 0 | 0:01.93 | 4644588 | 0 |
| `AspisRR195Presample.lean` | `rr-r195-Presample-a2` | check | 0 | 0:01.75 | 4622148 | 0 |
| `AspisRR195Presample.lean` | `rr-r195-Presample-emit` | object emission | 0 | 0:01.82 | 4629180 | 0 |
| `AspisRR195Revert.lean` | `rr-r195-Revert-a2` | check | 0 | 0:02.03 | 4623668 | 0 |
| `AspisRR195Revert.lean` | `rr-r195-Revert-emit` | object emission | 0 | 0:01.88 | 4637532 | 0 |
| `AspisRR195Arms.lean` | `rr-r195-Arms-a2` | check | 0 | 0:02.06 | 4643916 | 0 |
| `AspisRR195Arms.lean` | `rr-r195-Arms-emit` | object emission | 0 | 0:02.14 | 4650668 | 0 |
| `AspisRR195End.lean` | `rr-r195-End-a3` | check | 0 | 0:01.84 | 4627196 | 0 |
| `AspisRR195End.lean` | `rr-r195-End-emit` | object emission | 0 | 0:01.76 | 4637244 | 0 |
| `AspisRR195Plug.lean` | `rr-r195-Plug-a2` | check | 0 | 0:01.84 | 4630212 | 0 |

Earlier attempts (`rr-r195-Family-a1`, `rr-r195-Congr-a1`, `rr-r195-Blocks-a1` to `a5`, `rr-r195-Reduce-a1`, `a2`, `rr-r195-Outside-a1`, `rr-r195-Presample-a1`, `rr-r195-Revert-a1`, `rr-r195-Arms-a1`, `rr-r195-End-a1`, `a2`, `rr-r195-Plug-a1`) were against changed sources (tactic repairs, or a missing object of an earlier unchanged module for `Plug-a1` and `Blocks-a1`) and are not receipts. No proof was rerun with larger limits.

Out of scope: the real program; any bit figure.
Status: target not yet established.

landing check exits 0
