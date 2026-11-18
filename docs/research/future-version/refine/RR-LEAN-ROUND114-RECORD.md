# Round 114 — fixed-prefix bound; requested per-index bound OPEN

The ONE requested deliverable is **not established**. These are conditional
model helpers and a finite mathematical diagnostic, not an emitted-source
refinement, client attachment, or campaign theorem. Client pin remains
`aee17fea8c4c1a015fe04de70cef1a283be2519e`.

Initial fetch/merge of origin/future-version succeeded (exit 0), fast-forward
`e129d35cdcf` to `ec9a795ee03`. Read complete /Users/dominic/ZK/AGENTS.md,
worktree instructions, Round55's complete thirteen-obligation list and the
Round113 lead review at RR-LEAN-ROUND21.md. X20 is binding. Only new files and
the explicitly requested Round114 append are changed.

## Exact claim and remaining gap

The target remains, on the SAME chronological experiment and selected owner,

`E[1{Round113.E'_j}] <= E[1{Eligible'(j) AND PaidOrFinal(j)}] * Round44.coverage k`,

with explicit selected-owner Round71.k <= k, and the existing source opening
budget. No such theorem is claimed here. The same gate, event, index and
kernel must be retained. No independence premise is introduced.

`Round113.PaidOrFinal` (AspisRR113ChronologicalEvent.lean:56) contains
`j = Round111.finalIndex D (run H T)` and equality of beforeCalls with terminal
calls. `finalIndex` (AspisRR111IndexedEvent.lean:15) searches the completed log
using the completed observation's replay oracle and final forgery.
`Eligible'` and the selector are prefix-only; syntactic dependence of the
final-slot gate on a completed run has NOT been replaced by a proved
prefix-measurability or weighted scanner lemma for the actual experiment.
A definition inspecting a suffix might still be provably prefix-measurable
on a restricted operational experiment; this record asserts no impossibility.

Round104.trace_indexed_law is an exact equality with arbitrary complete
observation score. Instantiating its score with the conjunction leaves BOTH
event and gate inside the continuation's lazyMean. Round102.earliestQ22_coverage
bounds an unweighted ChainScannerEvent mass. Multiplying that bound by the
continuation probability of a suffix-dependent gate is not a valid generic
inference. The two-outcome diagnostic below proves this inference failure;
it is **not an Aspis E'_j counterexample**, an accepted-context counterexample,
or a ruling that the requested obligation is false. The per-index bridge,
including its actual selected absorb/frame/cache/owner-cap transport, remains
unproved in this round. No paid-only result is substituted for the target.

## Theorems, statements and hypotheses

Full statements, definitions and proofs with exact file lines are in
[RR-LEAN-ROUND114-STATEMENTS.md](RR-LEAN-ROUND114-STATEMENTS.md).
All four are in `lean/refine/AspisRR114PrefixBound.lean`, namespace
`AspisRR.Round114`:

- `capped_prefix_scanner` (:17): for a deterministic prefix before/table,
  lazyMean of ChainScannerEvent with RawScannerInside M is <= coverage k.
  Parameters O, iv, Q, k, x, absorb, kind, before, t, p, M are data.
  Hypotheses: Frame x kind absorb; kind != advance; kind != squeeze;
  every before entry cached in t; M.card <= 264*k. These are the explicit
  deterministic interface requirements of earliestQ22_coverage and the
  cardinal envelope. The last condition is NOT introduced as a new game
  hypothesis: the actual experiment must derive it from SourceOpeningBudget
  and the brief's selected-owner Round71.k <= k. This helper does not perform
  that transport. Conclusion follows from earliestQ22_coverage and symbolic
  choose monotonicity. No binomial numeral is evaluated.
- `fixed_gate_prefix_scanner` (:36): same data and five deterministic
  hypotheses, plus an arbitrary fixed proposition G. Bounds the mean of
  G AND ChainScannerEvent by indicator G * coverage k. G has no suffix
  argument. This does NOT show that PaidOrFinal can be used as G. It is a
  model helper, not a conditional-independence contract.
- `joint_trace_disintegration` (:53): data j, T, t, and arbitrary complete
  observation predicates event/gate, no hypotheses. Exact equality from
  trace_indexed_law, keeping their conjunction inside the residual mean.
  It supplies neither a bound nor measurability.
- `arbitrary_gate_product_inference_fails` (:70): no hypotheses. For two
  uniform outcomes, event = gate = {0}, event mean = 1/2, while joint mean
  1/2 is NOT <= gate mean 1/2 times kernel 1/2. This is an abstract diagnostic
  of a generic inference, not a changed Aspis experiment or event definition.

No hypothesis carrying the requested per-index conclusion, no new trust
contract, no axiom and no model/event/selector alteration is used. The helper
hypotheses above are not claimed as a theorem at the requested full scope.
The k=1 symbolic identity from Round103.kernel_one is reused without replay;
this round establishes no chronological bound at k=1.

## Validation and receipts

[RR-LEAN-ROUND114-RECEIPTS.json](RR-LEAN-ROUND114-RECEIPTS.json) preserves exact
commands, source revisions and SHA256, complete X20 LEAN_PATH, raw stdout,
stderr, exit, time.log, scope wall timestamps, peak RSS, swap, admission and
cgroup limits/events. Each compile used:

`FV_CAP_G=8 bash W/fv_slot.sh <attempt> 180 bash W/p0/rr/rr50-compile.sh AspisRR114PrefixBound <source-revision>`

The wrapper executes Lean 4.36.0-rc2 with
`lean -j1 -M7000 -DElab.async=false`, overlay W/p0/rr/objs-x20 first, then
exactly the roots in W/p0/rebuild-x20/final/lean_path_verifier_bind.txt.
No retired objs path is used. Existing committed dependency objects are
referenced, not copied. HOLD was absent immediately before each launch and
checked again by the wrapper; only one scope was active for this lane.
Admission receipts report reservations and memory availability. Cap8GiB,
MemoryHigh6GiB, MemorySwapMax0. Host lane footprint check: 89M.

- `W/receipts/rr-r114-prefix-1`: source cd7036377ed, exit1, wall2.23s,
  peak4432000KiB, swaps0. Incorrect qualification of SRun caused an elaboration
  error in the disintegration helper. Failed output includes sorryAx and
  is retained only as failure evidence; it is not accepted proof evidence.
- `W/receipts/rr-r114-prefix-2`: source b1b85409366, exit0, wall2.23s,
  peak4441260KiB, swaps0. Qualification corrected before retry. All four
  #print axioms outputs: `[propext, Classical.choice, Quot.sound]`.

No memory failure, larger cap, large concrete reduction, generated certificate,
full manifest, package replay, Rust/Aeneas/SBF gate or unchanged regression
was run. The only norm_num is the explicit two-element rational diagnostic.
No emission was imported directly and no new emission hash-check is claimed.

Out of scope: obligations10–13; joins(2)/(3); the endpoint; Rust conformance.
Obligation4 remains DONE at the Round90 lead-accepted conditional authored
operational-model scope. Obligation9 remains OPEN overall. Next deliverable
remains the original Round114 per-index bound, resolving the actual final-slot
gate through a proved operational bridge or weighted kernel. Round115's sum
is not started. Status: target not yet established.

Theorem locations (all in lean/refine/AspisRR114PrefixBound.lean):

- capped_prefix_scanner:17
- fixed_gate_prefix_scanner:36
- joint_trace_disintegration:56
- arbitrary_gate_product_inference_fails:72

Round114 landing review: review_landing.py HEAD origin/future-version exit0,
wall0.277s, reviewed fe0a24c7f41 against ec9a795ee03,
trial merged tree8ddd5f3eada9. **1/1 exact-source clean X20 compile entry**;
no unsound constructs, raised limits, missing source hashes, co-author lines,
or out-of-lane changes. Only the authorized master append is non-additive.
X21 informational; no Pool-dependent credit. Final fetch/merge exit0, already
up to date at ec9a795ee03. Subsequent changes are records only; focused compile
evidence reused without an unchanged rerun. The review checks landing hygiene,
not completion of the requested product bound. Round114 deliverable remains
INCOMPLETE; obligation4 DONE; obligation9 OPEN. Status: target not yet established.
