Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`, through round 170's `RR_end_collision_partition` as applied to the round 196 `genN`.
Terminal-arm target: NOT established. Round 217's `RR_end_N_comp_F` remains the strongest proved terminal-arm statement. This round delivers item 1 in full, item 2 (the classification) and the statement-level core of `ProverFirstPaid`. `ProverFirstPaid` itself, `RR_end_N_comp_G` and the size columns are not delivered. Status: target not yet established.

# Round 223

Eight new modules and nine object emissions, all under `lean/refine/`. No earlier file is edited, no earlier premise or theorem is changed. `origin/future-version` was merged before compiling. The round-196 fixture is used throughout (see the finding below).

## Where the round stopped

* Item 1 delivered: the cross-phase binding for every phase of a `ChainAt` chain (up to 88, including the `resume32` constructor), and the forged-row theorem restated with the payload function `PL` of the forged proof, on the endpoint's fixture.
* Item 2 delivered: the classification of the entries of the `genN` log by origin and address shape, the decodable-address consequence, and the binding of an honest-origin read to a forged-row read of the same address.
* Item 3, partly: `first_read_paid_or_bound`, the statement-level core of `ProverFirstPaid` for `prodNM`. Not delivered: `ProverFirstPaid` as defined in round 219, `RR_end_N_comp_G`, the size columns. The links still missing are listed under "Remaining" below.

## Finding: the fixture of round 222's forged-row theorem

Round 222's `genN_forged_rows_chained` is stated for `AspisRR.Round191.genN` (`AspisRR191Fixture.lean`: the call index is encoded in one salt byte). The endpoint theorems of rounds 196 to 218 (`RR_end_N_comp_F`, `prodNM`, `ProverFirstPaid`) are about `AspisRR.Round196.genN` (`AspisRR196_191Fixture.lean`: the client's per-call derivation, no call counter). The two are different definitions: `sampleN`, `saltsN`, `baseN`, `Blk`, `Good`, `entry_ownerN` exist once in each namespace, and `AspisRR222Forged` does not import the round 196 fixture. Round 222's theorem is therefore a statement about the older fixture. This round restates it for the round 196 `genN` (`genN_forged_rows_chained_PL`, `AspisRR223Forged.lean`), and every later theorem here uses the round 196 copies (`AspisRR196_193Owner.lean`, `AspisRR196_193Classify.lean`). The round 222 theorem and its object emission are not used by this round's modules.

## Theorems

Item 1, `AspisRR223Bind.lean` (imports round 220 only):
* `chain_phase_le` (`:28`): every `ChainAt` chain has phase at most 88.
* `step_merge` (`:42`): the non-inductive core. Two last steps (a `step` from phase `a` to `N = a+1`, or a `resume32` from `a` in 65 to 71 to `N = 73`) reading equal addresses give, from the induction hypothesis on the predecessors, equal phases, public data, first roots and tags, or a domain-prefixed predecessor state.
* `chain_binding_cross88` (`:80`): round 220's `chain_binding_cross` with no phase premise: two chains of one consistent log with equal states have equal phases, public data, first roots and (from phase 55) tags, or `Coll`, or `DomainPrefixAnswer`. No new excluded event is introduced; `DomainPrefixAnswer` has the mass of round 221.
* `chain_last_binding88` (`:165`), `frame_binding88` (`:181`): the forms for two reads of one address as the last step of two chains, and for two frames of one address.

Item 1, `AspisRR223Forged.lean` (round 196 fixture):
* `genN_result`, `genN_eq` (`:35`, `:31`): the experiment's output is the game's outcome and the verifier's decision.
* `genN_forged_rows_chained_PL` (`:48`): if the terminal decision accepts, the log is `before ++ (rows ++ T)`; there is a first root `root` with the erased message of row 0 equal to `.initial root`; `PL` of the forged proof is the message bytes of the erased rows; and every read of the forged proof's rows, at its index in the whole log, is a `RowRead` over the whole log with payload function `PL` and public data the forged statement.

Item 2, `AspisRR223Class.lean`, `AspisRR223Entry.lean`, `AspisRR223Node.lean`:
* `indexedLog_class`, `joint_chain_embed`, `joint_class` (`Class:44`, `:77`, `:107`): every entry of one honest call's simulator log has a leaf address, a tree-node address whose left child is the answer of an entry of the log (`NodeAddr`), a challenge input, or is the step of the honest call's own chain, embedded at its index in any larger log, with first root `indexedValue (saltsN tape h) (baseN m) H 18 0`, public data `Round155.fixedPublic` and payloads `Round87.payload`, at a phase `k <= 71`.
* `genN_entry_class` (`Entry:35`): every entry of the log of `genN tape C D` is, by round 193's `entry_ownerN` (round 196 form): a verifier entry (beyond the blocks); an adversary entry; a sampler entry whose address is not live (round 215's `liveB`); or a simulator entry of one honest call `m < n` whose address is a leaf address, a `NodeAddr` of the log, a challenge input, or the step of that call's chain in the whole log.
* `NodeInert` (`Node:76`): no node address of the log decodes at a table whose cells lie in the log. `NodeInert.of_notEv` (`:80`): the log has no two answers related by the shift (`Ev`, round 216). `NodeInert.of_sep` (`:92`): `NodeSepModel`, that `decFinal` rejects `Fixed.nodeAddress l r` at every table, which is the named assumption `NodeTagSeparated` stated for the model's node address.
* `decodable_class` (`Node:99`): an address that decodes at a table whose cells lie in an inert log is live, not a leaf address, not a challenge input and not a node address of the log. `run_log_consistent`, `tableBefore_cells`: every log entry of a trace is the oracle's answer; the cells of the table before the first read of an address are cells of the trace.
* `honest_read_forged_binding` (`AspisRR223Honest.lean:31`): in `genN` with acceptance, first-read budget `Q` and a `NodeInert` log, if `a` is decodable at a table with cells in the log, `a` is read at index `i0` with sampler or simulator origin, and `a` is read in the row part of the forged proof's verifier run, then the forged first root `root` (the erased message of row 0) equals the root of an honest call `m < n`, or `Coll`, or `DomainPrefixAnswer`. Proof: `genN_entry_class` at `i0` (adversary, verifier, sampler and leaf, challenge and node cases are excluded by decodability), `genN_forged_rows_chained_PL` for the forged read, `chain_last_binding88`.

Item 3, `AspisRR223First.lean`, `AspisRR223Paid.lean`:
* `firstMark_mark_false` (`First:24`): if the first read of `a` along `mark choose P` is unpaid, some entry of the run's log with address `a` has an origin that `choose` marks unpaid.
* `rows_cover`, `firstCell_in_rows` (`First:66`, `:94`): the first cell of row `n < 40` of the forged proof's chain is read in the row part `rowsR33 ... 40 0` of the verifier's log, at some index.
* `first_read_paid_or_bound` (`Paid:51`): let `a` be the first cell of row `n0 < 40` of the forged proof's chain in the round 196 `genN`, read in the game's trace, decodable at a table with cells in the log, with the premises of `honest_read_forged_binding`. Then `firstMark H a (prodNM tape C) = true` (the first read is paid), or the forged first root equals the root of an honest call, or `Coll`, or `DomainPrefixAnswer`.

## What this establishes and what it does not

Model theorems about the round 196 `genN` (statements about `genN`, `prodNM`, the explicit row schedule and the logs). Nothing about the real program or its refinement. Nothing constrains what the adversary submits or queries; the adversary's entries are classified by origin only.

`first_read_paid_or_bound` is not `ProverFirstPaid`. Remaining, in order:
1. The honest root is a root that `Reused` counts: `joint_root_drawn` (round 163) places `indexedValue ...` in the drawn roots of a call, given `TableAgrees H h.table` for the call's history; the agreement of each visit's history table with `H` along the block decomposition, and the identification of the visit's call with `callRecN`, are not proved here.
2. The forged first root is a committed root of the stored bytes: for an accepted run `parseSummed stored = some p` (`parsedS`) and `committedRoot p 0 = root0` (`OraclePortRootBytesC6.initial`); the identification of `root0` with the erased row-0 message of this log is not written for `genN`.
3. Canonical input: `ProverFirstPaid` is stated for `expE D (canon P)`, whose forged proof is `canonInput`'s (`R16CanonReduction.proof`), while `genN`'s verifier reads the raw forgery. The transport of the row reads is not proved.
4. The premises `hv`, the budget, acceptance and `NodeInert` of `first_read_paid_or_bound` are to be obtained from the premises of `ProverFirstPaid` (`binaryCollision` is `Coll`, `binaryCollision_coll`; budget `Q+1111` by `projected_first_reads`), with `DomainPrefixAnswer` and `Ev` (or `NodeSepModel`) in the freshness predicate and their masses charged in the restated bound.
5. `RR_end_N_comp_G` and the size columns.

`NodeSepModel` is not satisfied by the model's present node address: `Fixed.nodeAddress l r` is `0x12 || l || r`, and round 215's `node_parse_witness` and round 216's `node_decodes_anchor` show that such an address can decode at a table holding a cell with the answer `shiftS l`. `NodeInert.of_sep` is therefore a statement about the redesigned node format (`0x12 || l || 0xFF || r`, whose model is RR-KS round 9's `nodeC_ff_separated`), not about the pinned model; against the present model the usable route is `NodeInert.of_notEv`, which adds `Ev` (round 216, mass bounded there) to the excluded events.

## Sizes (units of 2^-100)

No restated bound exists, so no figure here is a theorem of this round. Round 221's `DomainPrefixAnswer` term is `Q * 2^-116` with the first-read budget `Q <= n * 786,507 + Q_H + 1111`; by arithmetic: `n = 1, Q_H = 0`: `Q = 787,618`, about 9.5 * 10^-30; `n = 1000, Q_H = 0`: `Q = 786,508,111`, about 9.5 * 10^-27; `n = 1000, Q_H = 2^40`: `Q = 1,100,298,135,887`, about 1.3 * 10^-23. Each is negligible against every other term and is not added to a stated theorem. Round 222's figures for `RR_end_N_comp_F` and the conditional figures are unchanged: `n = 1, Q_H = 0`: proved bound 0.314, 0.150 to 0.1507 conditional on `ProverFirstPaid`; `n = 1000, Q_H = 0`: proved about 163.8; `n = 1000, Q_H = 2^40`: about 3.11 * 10^10.

## Hypotheses

* `chain_binding_cross88`, `chain_last_binding88`, `frame_binding88`: consistency of the log with one function, the first-read budget `Q`.
* `genN_forged_rows_chained_PL`: acceptance by the terminal decision. No other premise.
* `honest_read_forged_binding`: acceptance, `v.1` equal to the `genN` log, the first-read budget `Q`, `NodeInert v.1`, a table whose cells lie in the log that decodes `a`, an honest-origin read of `a`, a forged-row read of `a`.
* `first_read_paid_or_bound`: the same, with the forged read replaced by `firstCell ... = some a` for a row `n0 < 40`, and `a` read in the game's trace.
* `NodeInert.of_notEv`: `not Ev L`. `NodeInert.of_sep`: `NodeSepModel`.

## Receipts

`RR-LEAN-ROUND223-RECEIPTS.json`; search path `RR-LEAN-ROUND223-LEAN-PATH.txt`. Cited attempts: `rr-r223-Bind-a1`, `rr-r223-Class-a7`, `rr-r223-Entry-a4`, `rr-r223-Forged-a2`, `rr-r223-Node-a2`, `rr-r223-Honest-a1`, `rr-r223-First-a2`, `rr-r223-Paid-a4`, and the object emissions of the unchanged sources (`rr-r223-*-emit-a1`, `rr-r223-Class-emit-a2`; `rr-r223-Prover219-emit-a1` for the round 219 module `AspisRR219Prover`, whose object was not present; `rr-r223-Forged222-emit-a1` for round 222's `AspisRR222Forged`, which no module of this round imports). Every cited compile: exit 0, swap 0, cgroup MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, peak RSS about 4.5 GiB, wall time between 2.0 and 5.6 seconds. `#print axioms` of every theorem: `[propext, Classical.choice, Quot.sound]` or a subset. No raised heartbeat, recursion or memory limit; the only `set_option` is `autoImplicit false`. Development attempts not cited: earlier numbered attempts of each module (name resolution, the round 191 versus round 196 fixture, omega side conditions, heartbeat timeouts on a `tauto` over an unfolded 18-level tree log, replaced by an abstract membership lemma), none with a memory kill. Reused: every import outside this round.

## Obligation list after round 223

1. to 8. as after round 186.
9. as after round 220.
10. as after round 186.
11. as after round 196.
12. as after round 189.
13. as after round 222, except: the binding is extended to phase 88 (`chain_binding_cross88`); the forged row reads are chains over the round 196 `genN` log with `PL` (`genN_forged_rows_chained_PL`); the honest-origin classification is closed (`genN_entry_class`, `decodable_class`, `honest_read_forged_binding`); the statement-level core of `ProverFirstPaid` is closed (`first_read_paid_or_bound`). Open: the five links listed under "What this establishes and what it does not" (honest root counted by `Reused`; forged first root counted by `Reused`; canonical-input transport; derivation of the premises and the freshness predicate with the `DomainPrefixAnswer` and `Ev` masses; `RR_end_N_comp_G` with sizes).
14. as after round 191.
15. as after round 196.

Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
