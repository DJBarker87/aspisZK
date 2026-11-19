Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`.
Terminal-arm target: **not proved**. The complete two-call END product/reference
transport, the every-adversary numerical terminal bound and its one-eps
`RR_end_collision_partition` instance remain open. This is a partial model
result and a compiled composition mismatch, not the requested completed bound.

The exact new results are:

- `Tree.coordinateEquiv` identifies the independent syntactic tree samples
  with an occurrence-indexed State vector. `Tree.evaluated_coordinate` identifies
  every evaluated child with its occurrence, and `Tree.indexed_child_coordinates`
  identifies the entire old `Round174.childGuards` list with a fixed projection
  of that vector. The selected occurrences exclude the published root
  (`child_cells_no_root`). These are deterministic identities; the evaluated
  vector is not asserted to have the product law on the complete campaign.
- `Tree.fresh_coordinate_law` and `Tree.fresh_guard_coordinate_law` transport
  the independent tree law to these coordinates, retaining exactly the
  original all-reads-fresh indicator. They do not assert freshness relative
  to the two-call campaign's preceding phases or its pre-sampled leaves.
- `logical_reads_eval` identifies the independent logical-write log and the
  full reconstructed original view together. `logical_coordinate_law` proves
  their exact score law, with arbitrary byte-string addresses, adaptive
  branches, cache hits and complete outputs. This is an equality, without
  normalization or an assumed conditional distribution.
- `campaign_cell_sample` identifies every actual cell of both round168 trees
  with either an installed eligible label or an answer at an actual sampled
  logical first-write coordinate. Derivation cells cannot be mistaken for
  tree cells: their frame widths differ. `two_call_cell_sample` proves the
  same identification for EVERY continuation of the original two honest
  calls, including a terminal verifier. The auxiliary honest-read inclusion
  premise is discharged in both instances. Neither statement asserts that
  the resulting chronological index is a fixed, reference-independent index.
- `charged_terminal_coordinate_law` composes adaptive pre-sampling and the
  logical-cell law on the original materialized round168 END experiment.
  The noninjective salt branch is zero by the existing Collision accounting;
  the original chargedTerminal predicate remains in the score. The sampler,
  semantic phases, opening hits, retained histories and terminal output are
  reconstructed. This is the logical-cell law, not the remaining public-root
  and reference-cache factorization.
- `projected_fixed_windows`, `projected_reference_windows`,
  `reference_three_term` and `guarded_three_term` prove the combined estimate
  `W*B/2^256 + Q*S/2^256 + Q*G/2^256` for one sampled State vector.
  Label, seed and touch selectors may repeat or overlap: no independence
  between those inventories is assumed. Honest retained-write addresses
  supply the full guard grammar, which constructs the stopped-cache
  transport for every suffix. An arbitrary good-event indicator is retained
  on the left and removed only by nonnegative domination. The public suffix
  and reference base are independent of that sampled vector in this theorem's
  type. Their identification with the campaign remains unproved.

All full statements and source line references are in
[RR-LEAN-ROUND177-STATEMENTS.md](RR-LEAN-ROUND177-STATEMENTS.md).
These are authored model results, not source-helper refinements, emitted-code
refinements or a release security result. No earlier theorem, premise or
event is changed. The running obligation record is appended as requested.

The compiled mismatch is `staged_tree_not_fresh` in
`AspisRR177Mismatch.lean`. For every injective salt vector, every installed
eligible-label vector and every remaining oracle, position 2 of the first
actual honest tree is already present in `Round174.stagedTable`. Therefore
that actual tree's full read log does NOT satisfy `Round171.FreshLog` relative
to that table. Applying round176's all-reads-fresh tree law directly at this
stage selects an empty subbranch. This does not refute the terminal bound
or either earlier law.

The smallest needed addition is a partially pre-sampled tree product law:
retain the eligible-leaf cache hits and independently draw only its remaining
logical first writes, then compose both calls and the public/background phases
with the original Collision indicator. `staged_logical_reads_fresh`,
`logical_coordinate_law` and the every-continuation cell identification give
the corrected logical-cell form. They do not yet re-index and factor that
joint law into public roots/background and the fixed guard coordinates needed
by `guarded_three_term`. A second compiled mismatch, `repeated_query_budget_mismatch`, shows why
END's first-read budget cannot simply be substituted for the reference
kernel's issued-log length bound: two queries to the same address use one
first read. Deduplicating the seed/touch tests, or proving a separate total
issued-query budget already covered by the same experiment, is also needed.
These are the exact stopping points. No transport or
probability inequality is introduced as a hypothesis to bypass it.

The remaining hypotheses, with their scope, are:

| Result family | Hypotheses and justification |
| --- | --- |
| Tree coordinates, projections and evaluated cells | Ordinary tree, salt/address function, oracle, height, index and sample data. No probabilistic or adversary hypothesis. The coordinate law retains freshness as an indicator. |
| Logical reconstruction and coordinate laws | Decidable address equality and the finite nonempty answer alphabet. A logical-cell lookup additionally requires an originally issued honest read absent from the initial table. The campaign and arbitrary-continuation instances prove that inclusion. |
| Staged cache source | A table hit; the proof identifies which install supplied it. Tree frame widths exclude the salt derivation install. |
| Three-term reference kernel | Finite sampled State vector, fixed coordinate selectors and decoders, arbitrary public oracle program and reference base, a window budget and an issued-log length budget (including repeats). These are counting and structural parameters, not an END attachment. |
| Guarded three-term kernel | Every retained honest write has one of the three guards; arbitrary good predicate in the score. This is a premise on honest writes only, and it is not claimed discharged for the complete campaign reference law. |
| Freshness mismatch | Injective salt vector, exactly the good branch of adaptive pre-sampling. This is not a restriction on adversarial submissions or queries. |

No new proposition constrains adversarial submissions or query addresses.
The two-call continuation quantifier is unrestricted; it does not generalize
round168's fixed honest-call schedule to arbitrary schedules or extra calls.
The original fixed-campaign theorem is not promoted to an every-adversary
terminal mass estimate.

Validation evidence is in
[RR-LEAN-ROUND177-RECEIPTS.json](RR-LEAN-ROUND177-RECEIPTS.json), using
[RR-LEAN-ROUND177-LEAN-PATH.txt](RR-LEAN-ROUND177-LEAN-PATH.txt).
The final-source successful attempts are:

| Module | Attempt |
| --- | --- |
| AspisRR177Coordinates.lean | rr-r177-coordinates-4 |
| AspisRR177Kernel.lean | rr-r177-kernel-2 |
| AspisRR177Logical.lean | rr-r177-logical-3 |
| AspisRR177Campaign.lean | rr-r177-campaign-3 |
| AspisRR177Guards.lean | rr-r177-guards-7 |
| AspisRR177Mismatch.lean | rr-r177-mismatch-5 |
| AspisRR177Audit.lean | rr-r177-audit-1 |

Focused X20 compiles precede the frozen declaration audit. The final audit
covers all 37 new theorems. Its accepted axiom sets contain only propext,
Classical.choice and Quot.sound, or subsets of them. Failed attempts retain
their separate source hashes and exits in the receipts. Each compile uses
the 8 GiB cgroup cap and zero swap. No raised limit, memory-killed attempt,
package-wide replay or unchanged successful compile rerun is used. Earlier
read-only dependency objects are reused. The occurrence carrier's transparency
was changed at its own declaration before the dependent guard proof; its
changed source was compiled again.

`origin/future-version` was merged before proof work and its later baseline
update was merged before the final audit. Every commit, including that merge,
was preceded by a disk-space check above 5 GiB.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.

landing check exits 0
