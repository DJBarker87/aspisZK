Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the N-call experiment `genN` (round 196's `RR_end_collision_partition_N_average`, whose `terminal` premise is the mass of `Round170.chargedTerminal` at `N` calls, at most `threeTermN`).
Terminal-arm target: NOT proved. This round proves the phase law of the interleaved run (item 1), the freshness of a call's hidden labels against the view before that call on the event that the view has not read them (item 2, label part), and does not reach the trees-first reorder (item 3), `terminal_N`, or its plug into the consumer. The `terminal` premise stays a premise.

# Round 198

Three new modules in `lean/refine/` (`AspisRR198Stage`, `AspisRR198Phase`, `AspisRR198Fresh`); no earlier file is edited, no premise or earlier theorem is changed, nothing constrains what the adversary submits or queries, no bound on `n` is used. Status: target not yet established.

## Item 1: the phase law of `genN` as a recursion on `CampN`

`AspisRR198Phase.lean` (model statements about `genN`; no probability is bounded).

- `callPhases` (Phase:39) and `phasedLog` (Phase:48): `phasedLog tape K k C h` is defined by recursion on `C : CampN n`. An adversary read contributes one entry, an honest call contributes its sampler segment followed by `callPhases` (tree reads, public semantic rows and challenge, the two opening replays) computed from the history at the call, then the rest of the campaign at the updated history. `submit P` contributes `(eval K P).1`.
- `stepC_log` (Phase:61): the simulator segment of a call is `callPhases (saltsN tape hx) (baseN hx.replies.length) K`.
- `phasedLog_eq` (Phase:67): for every tape, oracle, campaign `C`, index `k` and history, `phasedLog tape K k C h = (canonBlocks tape K k C h).flatMap Blk.log`.
- `genN_phase_log` (Phase:87): for every tape, campaign, decoder and oracle there is `V` (the terminal verifier's reads) with `(run K (genN tape C D)).1 = phasedLog tape K 0 C Round168.Fixed.initial ++ V`.
- `indexed_congr`, `callPhases_congr` (Phase:97, 117): the tree, its read list and `callPhases` depend on the salt function only at the `2^18` leaf positions.
- `staged_call_block` (Phase:170): on the complete staged oracle `Kst tau labels H` of a tape with pairwise distinct seeds (`GoodTape`) and injective salts, every call block `Blk.call S CL v` of the canonical run, preceded by `k` call blocks, has `k < n`, its history salts at every position `i < 262144` equal the sampled `(tau k).2 i` (a function of the carrier, not of the history), and `CL = callPhases (sigT tau k) (baseN k) (Kst tau labels H)`.
- `Kst_derivation`, `leaf_label_staged` (Phase:139, 148): the staged oracle answers the sampled salt at each derivation address, and the leaf value at the leaf address of the sampled salt of position `p >= 2` of call `a` is the sampled label `labels (hiddenN n a p h)` of round 197's carrier.

`AspisRR198Stage.lean` (pre-sampling with the hidden labels, round 174's `eligible_presampling` for `n` calls over round 196's fixture, carrier indices of round 197).

- `hcN`, `hidAddr` (Stage:39, 74): the coordinate and leaf address of the salt of hidden leaf `j : Fin (Bc n)`; `hcN_injective`, `hcN_hiddenN`, `LA_injective`, `hidAddr_injective`, `addr_hid_separate` (derivation addresses have width 138, leaf addresses 514).
- `stage_law` (Stage:106): for a tape with distinct seeds, every program `p` and score, `lazyMean p emptyTable score` is the mean over the salt vector `vals : Fin (n * 262144) -> State` of: if `vals` is injective, the mean over `labels : Fin (Bc n) -> State` of `lazyMean p (stagedT n t vals labels) score`; otherwise `lazyMean p (install (addrFin t) vals emptyTable) score`.
- `staged_answers`, `staged_derivation`, `staged_hidden` (Stage:127 to 148): the complete staged oracle has the intended answers at both stages.
- `tape_stage_law`, `average_mass_staged` (Stage:166, 219): the same averaged over the tape, as a mean over `tau : Fin n -> Coord`; `average_mass_staged` is the form for `Round154.mass (genN t C D) Ev` over tapes with distinct seeds.

What item 1 establishes: the run of `genN` call by call with adversary blocks between calls, and the exact two-stage pre-sampled form of its lazy law for every `n`, with each call's three phases a function of the carrier. Round 173's `public_phase_logical_law` (generic in program and table) then gives the `renewalMean`/`logicalReads` form at `stagedTau`; it is not restated. What it does not establish: the non-injective-salt branch is kept as a term (round 170's `campaign_noninjective_salt_paid` for `n * 262144` salts is not proved here), and no domination by a first-bad event (the N-call `charged_terminal_first_bad` and `terminal_eligible_window`) is proved.

## Item 2: freshness of a call's hidden labels (label part)

`AspisRR198Fresh.lean`. The labels of call `m` are the block `lb m : Fin 262142 -> State`; `labsOf`, `labEquiv` (Fresh:39, 63) identify blocks with the flat carrier `Fin (Bc n) -> State`.

- `Kst_block_agree` (Fresh:119): two label vectors differing only in block `m` give the same staged answer at every address that is not `LA ((tau m).2 p)` with `p >= 2`.
- `TouchLab` (Fresh:105): some entry of the view before call `m` (every origin) has as input a hidden leaf address of call `m`.
- `view_ref` (Fresh:161): if not `TouchLab`, the view equals `viewRef`, the view with block `m` zeroed, which does not depend on block `m` (`viewRef_update`).
- `fresh_labels` (Fresh:173), `fresh_labels_flat` (Fresh:198): for every `G >= 0` of the view and the block, the mean over the uniform labels of `G (view) (block m)` restricted to labels with no touch is at most the mean over labels of the mean over a fresh uniform block `c` of `G (viewRef) c`. Given the view, on the event that it has not read the block, the block is uniform and independent of it. Round 195's `Wref`/`arms_bound` argument for the derivation addresses and seeds has the same shape.

What it does not establish: `TouchLab` is not charged. The adversary-origin entries are the shape of round 195's arm B (the leaf address of a sampled salt among the adversary entries); the sampler-origin entries have width 138 or 0 (`sampleN_entry_width`) and cannot be leaf addresses (width 514); the simulator-origin entries of earlier calls are leaf addresses of earlier calls' salts (distinct from call `m`'s when `vals` is injective) or tree-node, semantic-row, challenge addresses whose frames have not been separated from `LA` in this round. The tree-input freshness of the guards (child values, salts as guards) and the terminal verifier tail's relation to the labels are not treated.

## Item 3 and beyond (NOT proved; where this round stopped)

The trees-first reorder for `n` calls, the identification of the staged carrier (`stagedTau`, `Kst`) with round 197's `XN n tree` (the `FullTree` samples), `terminal_first_bad` for the interleaved run, `terminal_N`, and the plug into `RR_end_collision_partition_N_average` were not attempted. No counterexample was found; nothing in items 1 and 2 contradicts the target. The next step in the order given: charge `TouchLab` (adversary part by arm B over the staged oracle, honest part by frame separation), then the N-call `terminal_eligible_window` using `staged_call_block`.

Hypotheses of the new theorems: `GoodTape n (tapeOf tau)` (pairwise distinct seeds, charged by round 196's seed-collision term `C(n,2)/2^256`) and injectivity of the salt vector `(tauEquiv n tau).2` (the salt-collision branch, charged by round 170's mechanism at `n * 262144` salts, open for `n` calls). Neither restricts the adversary.

## Receipts

Receipts are in `RR-LEAN-ROUND198-RECEIPTS.json` (search path in `RR-LEAN-ROUND198-LEAN-PATH.txt`). Accepted attempts: `rr-r198-Stage-a3` (check and emission, exit 0), `rr-r198-Phase-a4` (check and emission, exit 0), `rr-r198-Fresh-a7` (check, exit 0); each with swap 0 and cgroup caps MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. `#print axioms` for every theorem of the three modules: `[propext, Classical.choice, Quot.sound]` (`LA_injective`: `[propext, Quot.sound]`; `sampler_mem`: `[propext, Quot.sound]`). Replaced attempts (no result claimed): `Stage-a1` (exit 1, type mismatch in the decidability instance and an argument order), `Stage-a2` (check of the corrected source, exit 0; the same source was then emitted as `a3` because `Phase` imports its object), `Phase-a1` (exit 1, import object not yet emitted), `Phase-a2` (exit 1, three tactic errors), `Phase-a3` (exit 0; the same source emitted as `a4`), `Fresh-a1` to `Fresh-a6` (exit 1, section-variable and instance errors, each followed by a changed source). Imports are earlier rounds' emitted objects, reused, not recompiled.

## Obligation list after round 198

1. to 8. as after round 186.
9. terminal-arm mass bound for `N` calls OPEN; reduced: kernel and guard marginals for `n` trees DONE (`kernel_XN`); the interleaved phase law and the two-stage pre-sampling with hidden labels DONE (`genN_phase_log`, `staged_call_block`, `average_mass_staged`); label freshness against the view DONE on the no-touch event (`fresh_labels_flat`); open: charging `TouchLab`, tree-input (guard) freshness, the salt-collision branch for `n * 262144` salts, `terminal_eligible_window` and first-bad domination for `genN`, the trees-first reorder onto `XN n tree`, then the mechanical restatements.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 196; the `terminal` premise of `RR_end_collision_partition_N_average` OPEN; FreshKS at `N * 786,507 + Q_H` OPEN.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
