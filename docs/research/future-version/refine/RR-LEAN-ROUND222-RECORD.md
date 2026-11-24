Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to `genN`.
Terminal-arm target: NOT established. Round 217's `RR_end_N_comp_F` remains the strongest proved terminal-arm statement. This round delivers item 1 in full, the first half of item 2, and a finding about the phase range of the cross-phase binding. The classification of honest-origin first reads, `ProverFirstPaid` and `RR_end_N_comp_G` are not delivered. Status: target not yet established.

# Round 222

Seven new modules and one object emission, all under `lean/refine/`. No earlier file is edited, no earlier premise or theorem is changed. `origin/future-version` was merged before compiling. The round-220 module `AspisRR220Cross` was compiled again from its unchanged source only to emit its missing object.

## Where the round stopped

* Item 1 delivered: the read structure of the verifier's rows, as `ChainAt` facts over the verifier's log, for every accepted run and for every proof of the required message shape.
* Item 2, first half delivered: in `genN`, the forged proof's row reads are `ChainAt` facts over the whole experiment log.
* Item 2, second half (classification of honest-origin first reads of those frames) not started. Item 3 (`ProverFirstPaid`, `RR_end_N_comp_G`, the three size columns) not started.
* One of the statements as worded in the brief is false; it is refuted below and the corrected forms are the delivered theorems.
* One gap found in the consumer's interface: `chain_binding_cross` (round 220) covers phases up to 64; the forged rows 32 to 39 have phases 73 to 88.

## Theorems

Notation: `RowRead x V c1 pl i a u` (`AspisRR222Chain.lean:17`) says that the read `(a, u)` at index `i` of `V` is the step of a chain `ChainAt x V c1 pl n i u` at a phase `n <= 88`, or a squeeze `a = challengeInput s` of a state `s` that a chain reaches at a challenge phase at an index below `i`. `Classified x V c1 pl` (`:22`) says every read of `V` is a `RowRead`. `RowShape D stored H pub pf` (`AspisRR222Verifier.lean:55`) says the message of row 0 has the constructor `initial` (with first root) and the messages of rows 1 to 39 have the constructor `payload`; it is a condition on the submitted proof, not on the log. `PL` is the payload function: the framed message bytes of each row.

Part A, `AspisRR222Rows.lean` (read lists of the explicit row schedule `AspisRefine.Operations.row`, which `row_eq` identifies with the unchanged sampler):
* `row_zero_log`, `row_plain_log`, `row_reseed_log`, `row_query_log` (`:18`, `:35`, `:51`, `:165`): the complete read list and next state of row 0, an ordinary row, row 26 (with the reseed read) and row 31 (absorb read and eight paired reads), for every oracle.
* `pairs_eval`, `pairsX_get`: the paired reads of the Q22 block.
* `scanOut_state`, `scanOut_first` (`:121`, `:150`): the state returned by the Q22 scan is the start state or one of the advance answers; after the first iteration (`draws < 64`) it is always an advance answer. This is the case split behind `resume32`.

Part B, `AspisRR222Chain.lean` (one row extends a classified log):
* `producing_*` lemmas: the producing input at each phase of rows 0 to 39 is the absorb, advance, reseed or initial frame (phases `2i+1`, `2i+2`, `2i+2`, `2i+3`, `2i+9`, `2i+10` by range of `i`).
* `plain_step_gen`, `plain_step`, `plain_step73` (`:93`, `:125`, `:142`): an ordinary row classifies its three reads and reaches the next phase; row 32 continues from the eighth advance or resumes from an earlier one.
* `zero_step`, `reseed_step`, `pairs_seg`, `query_step` (`:238`, `:277`, `:310`, `:371`): rows 0, 26 and 31.

Part C, `AspisRR222Verifier.lean`:
* `rows_log_eq` (`:279`): the row part of the verifier's log is the flattened row logs.
* `row_inv`, `inv_all` (`:228`, `:261`): by induction over the 40 rows, the log of the first `n` rows is classified and the state after row `n` is reached at the phase that row `n+1` continues from.
* `classified_chained` (`:297`): a classified log is `LogTranscriptChained`.
* `verifier_rows_chained` (`:346`), ITEM 1: for a proof with `RowShape`, there is a first root `root` (the message of row 0) such that, with public data `pub` and payloads `PL`, every read of the row part of the log is a `RowRead`; some chain reaches phase 88; the row part is `LogTranscriptChained`.
* `verifier_log_chained` (`:370`): the same for the verifier's whole log (row part followed by the decision's reads) placed after any earlier log `before`, for the indices of the row part.

Part D, `AspisRR222Accept.lean`:
* `dV_accept_details`: acceptance by `dV_aspisR33` gives the schedule guard, length 40 and a parse.
* `accepted_rowShape`: acceptance by the terminal decision implies `RowShape` (rows 0 to 32 by the guard's `messageValid`, row 33 by `derived33` being a payload, rows 34 to 39 by `AlignedCert`).
* `accepted_verifier_chained` (`:130`), ITEM 1 for accepted runs: if the terminal decision accepts, all of `verifier_rows_chained` and `verifier_log_chained` hold, with no premise.

Part E, `AspisRR222Counter.lean`:
* `not_chain_at_one`, `unconditional_false` (`:21`, `:120`): COUNTEREXAMPLE to the unconditional wording of item 1. For every decoder, stored bytes, public data and oracle, the proof `badProof` whose every message is the empty `payload` has a row part of the verifier's log that is not classified for any root and any payload function: the row-0 message has the wrong constructor, the sampler's totalisation branch reads one squeeze at the initial state, and row 1's absorb read starts at the bare initial state. The corrected forms are `verifier_rows_chained` (premise `RowShape`) and `accepted_verifier_chained` (premise: acceptance, which implies `RowShape`). The unconditional claim was never needed by the consumer, which concerns accepted runs.

Part F, `AspisRR222Forged.lean`:
* `genN_result`, `genN_eq`: the experiment's output is the game's outcome and the verifier's decision.
* `genN_forged_rows_chained` (`:49`), ITEM 2, first half: in `genN`, if the final decision is accepted, the log is `before ++ (rows ++ T)` with `before` the log of the game, and every read of the forged proof's rows, at its index in the whole log, is a `RowRead` over the WHOLE log with public data the forged statement. The honest calls' chains (`joint_log_chained`, round 163) live in the same log.

Part G, `AspisRR222Bind.lean`:
* `chain_last_binding` (`:18`): two chains of one consistent log that read the same address as their last step have equal phases, public data and first roots, or `Coll`, or `DomainPrefixAnswer`. This is `chain_binding_cross` with equal last addresses in place of equal states; the phase bound is round 220's, `n, m <= 64`.

What this establishes: model theorems about the explicit byte schedule of the R33 verifier rows (statements about `rowsR33` and the acceptance event of `dV_aspisR33`), and the placement of those reads in the `genN` log. It does not establish: anything about the real program or its refinement; the link from `firstCell (chainR33 ..)` of the forged hit's start to the head of a particular row's read list as an index (the classification covers every read of the rows, which includes that head, but no index or phase is named for it); the classification of honest-origin first reads; `ProverFirstPaid`; any mass bound.

## Finding for the next round

`chain_binding_cross` and `chain_last_binding` need `n, m <= 64`. The forged proof's rows 32 to 39 are at phases 73 to 88 (`producing_late_abs`), and `ForgedStartData` ranges over rows below 40. A hit start at a row from 32 on is therefore not covered by the binding available. Extending `chain_binding_cross` to phase 88 needs the `resume32` case: a chain that resumes at phase 73 from phase `m` in 65 to 71 against a chain that steps from 72 has the same state at a different phase; the induction on the predecessors gives equal phases or `Coll`, so the case closes, but it is not proved here. This is the next concrete deliverable, together with the classification of honest-origin first reads (sampler derivation addresses, simulator tree reads under `NodeTagSeparated`, leaf reads, honest chain frames).

## Sizes (units of 2^-100)

No restated theorem exists, so no figure here is a theorem of this round. Round 221's conditional figures are unchanged: `n = 1, Q_H = 0`: 0.150 to 0.1507 conditional on `ProverFirstPaid`, proved bound 0.314 (`RR_end_N_comp_F`); `n = 1000, Q_H = 0`: 0.150 to 0.1507 conditional, proved about 163.8; `n = 1000, Q_H = 2^40`: about 3.11 * 10^10. The round-221 term `Q * 2^-116`, with the first-read budget `Q <= n * 786,507 + Q_H + 1111` (the form `single_pass_KS_Z` uses), is by arithmetic: `n = 1, Q_H = 0`: `Q = 787,618`, about 9.5 * 10^-30; `n = 1000, Q_H = 0`: `Q = 786,508,111`, about 9.5 * 10^-27; `n = 1000, Q_H = 2^40`: `Q = 1,100,298,135,887`, about 1.3 * 10^-23. Each is negligible against every other term and is not yet added to a stated theorem.

## Hypotheses

* `verifier_rows_chained`, `verifier_log_chained`: `RowShape` (a condition on the submitted proof's message constructors).
* `accepted_verifier_chained`, `genN_forged_rows_chained`: acceptance by the terminal decision. No other premise; nothing constrains what the adversary submits or queries.
* `chain_last_binding`: consistency of the log with one function, the first-read budget `Q`, the phase bounds `n, m <= 64`.
* `unconditional_false`: none (a universally quantified refutation).

## Receipts

`RR-LEAN-ROUND222-RECEIPTS.json`; search path `RR-LEAN-ROUND222-LEAN-PATH.txt`. Cited attempts: `rr-r222-Rows-a10`, `rr-r222-Chain-a12`, `rr-r222-Verifier-a12`, `rr-r222-Accept-a8`, `rr-r222-Counter-a6`, `rr-r222-Forged-a3`, `rr-r222-Bind-a2`, `rr-r222-Cross220-a2` (object emission of the unchanged round-220 module). Every cited compile: exit 0, swap 0, cgroup MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, peak RSS about 4.5 GiB, wall time between 1.8 and 15.3 seconds. `#print axioms` of every theorem: `[propext, Classical.choice, Quot.sound]` or a subset. No raised heartbeat, recursion or memory limit, no `set_option`. Development attempts not cited: earlier numbered attempts of each module (name resolution, simp normal forms, index arithmetic), none with a memory kill. The objects of the first four modules were emitted into the lane's object directory in dependency order; the later modules import them. Reused: every import outside this round.

## Obligation list after round 222

1. to 8. as after round 186.
9. as after round 220.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 221, except: the verifier rows' read structure is CLOSED for accepted runs (`accepted_verifier_chained`), and the forged proof's row reads are `ChainAt` facts over the `genN` log (`genN_forged_rows_chained`). Open: extension of `chain_binding_cross` to phase 88 (forged rows 32 to 39); the classification of honest-origin first reads of the forged frames; `ProverFirstPaid` for the real prover outside `Coll` and `DomainPrefixAnswer` under `NodeTagSeparated`; the restated FreshKS bound `RR_end_N_comp_G`.
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
