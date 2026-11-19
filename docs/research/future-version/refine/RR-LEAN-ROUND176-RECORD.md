Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`.
Terminal-arm target: **not proved**. This partial round does not establish
the requested integrated END transport, the every-adversary terminal-arm
bound, or the one-eps `RR_end_collision_partition` instance.

All new results are authored model theorems. No source-to-model refinement
or release security claim is made. Earlier round sources and theorem
premises are unchanged. The required running obligation record is appended.

The exact new claims are:

- `Round176.projected_guesses`, `fixed_touch_bound` and
  `reference_touch_bound` prove the single-candidate touch kernel
  `Q * G / 2^256`. Guard coordinates can repeat: the proof unions their
  marginal uniform laws, rather than asserting that the guard occurrences
  are independent. The oracle address carrier remains byte strings.
- `guarded_touch_transport` keeps an arbitrary good-event indicator in the
  original guarded-cache submass, drops it only by nonnegative domination,
  and applies the reference touch bound. `guarded_touch_coverage` constructs
  `Round132.StoppedCoverage` for every suffix from the honest-write grammar.
  These are reference-cache results over explicitly sampled coordinates;
  they do not identify the campaign's evaluated child values with those
  coordinates.
- `leaf_touch_candidate` and `parent_touch_candidate` prove that exact
  salted-leaf and parent addresses test one candidate per query: the salt
  at offset 482 or the left child at offset 1, selected by frame length.
  `tree_touch_shape` covers every actual indexed-tree write with this
  grammar. `tree_touch_coverage` gives the corresponding stopped reference
  certificate for every suffix, including cached reads and a terminal verifier.
- `campaign_touch_count` proves 1,048,574 guard occurrences for the two
  trees: 524,288 salts and 524,286 parent-left-child occurrences. This is
  an occurrence census, not an assertion of independent guard values,
  distinct addresses across the two trees, or an END probability estimate.
- `HashTree.values_injective`, `inputs_nodup` and
  `indexed_inputs_nodup` prove a symbolic distinct-input criterion from
  distinct leaf addresses and local oracle-output injectivity. The proof
  distinguishes leaf and parent frames and descends through hash expressions;
  it does not normalize a concrete height-18 recurrence.
- `campaign_tree_inputs_nodup` discharges that criterion for each actual
  height-18 tree on round168's original END campaign, off its existing
  Collision event, for every submitted `f` and decoder `D`. Its premises
  are only the original campaign parameters and Collision exclusion.
  `campaign_tree_included` identifies the issued reads, and
  `campaign_hash_injective` derives the needed local injectivity from
  Collision exclusion and the existing proved query budget. This campaign
  still has round168's fixed adversary; quantification over `f` is not a
  theorem about every adversary.
- `HashTree.fresh_tree_law` proves exact complete-view equality between a
  lazy honest tree with its `FreshLog` indicator and independent syntactic
  cell draws with the SAME indicator. `fresh_tree_domination` drops that
  indicator only for a nonnegative score. `perfect_program` and
  `perfect_inputs` identify this syntax with the pre-existing indexed
  program and postorder log at every height. These do not compose the
  entire two-call campaign or prove freshness relative to all preceding phases.

Full statements, including every parameter and hypothesis, and source line
references are in [RR-LEAN-ROUND176-STATEMENTS.md](RR-LEAN-ROUND176-STATEMENTS.md).
The supporting data definitions are in the corresponding Lean sources.

The hypotheses and their scope are:

| Theorems | Hypotheses and justification |
| --- | --- |
| Projected/fixed/reference touch kernels | Finite uniform State coordinates; arbitrary coordinate selector and decoders; candidate-list or reference issued-query budget. These are mathematical counting parameters. The reference program and initial table have no sampled-coordinate argument. They are not asserted to be the actual campaign reference. |
| Guarded touch transport and coverage | Every honest retained write is guarded; arbitrary good predicate; reference query budget. The shape premise concerns honest write addresses only. The good predicate is retained in the left submass, not assumed true. |
| Address equations, tree guard shape/count and tree coverage | Ordinary tree inputs, salt function, oracle and base table. There is no entropy, adversary or query-shape premise. |
| Hash-expression injectivity and distinct inputs | Fixed leaf width, distinct leaf coordinates/addresses and local output injectivity on the named tree inputs. These are intermediate deterministic criteria; their campaign instance is proved separately. |
| Perfect-tree and subtree identities | Ordinary symbolic height/index and tree parameters only. |
| Renewal and fresh-tree laws | Uniform State draws; arbitrary score and base table. Freshness is an indicator in the conclusion, not an assumed law. The domination theorem additionally requires nonnegative score. |
| END campaign instance | Original round168 tape, submitted input, decoder, IV, oracle and call index, with the existing Collision exclusion. The original query budget is reused as a theorem. No restriction on submitted bytes is added. This does not generalize the campaign's fixed adversary. |

The exact stopping point is the composition of these tree-local results
with the complete original experiment. The next deliverable must:

1. Join the two trees and salt pre-sampling with their chronological caches,
   the public empty sampler read, both 73-read semantic phases and opening
   replays, retaining the original Collision indicator. Separate fresh-tree
   equality and input distinctness do not supply this join.
2. Factor the public-root/background law from the eligible 524,284 leaf
   labels, two seeds and salt/child guard coordinates. In particular,
   `reference_touch_bound` cannot be applied directly to the evaluated
   `childGuards` list merely from its length.
3. Prove the combined label-window, seed-match and touch bound on that END
   law for an unrestricted adversary continuation, then the terminal-arm
   target for every adversary. No such proposition is assumed here.
4. Substitute that proved target into `RR_end_collision_partition`, leaving
   only the outside eps. No new endpoint instance is asserted in this round.

No requested statement is refuted in this round. The remaining work is
unfinished proof composition, not a compiled counterexample or a changed
security contract.

Validation receipts are in
[RR-LEAN-ROUND176-RECEIPTS.json](RR-LEAN-ROUND176-RECEIPTS.json), with the
committed path list in
[RR-LEAN-ROUND176-LEAN-PATH.txt](RR-LEAN-ROUND176-LEAN-PATH.txt).
Each changed smallest module was compiled before its dependent module.
The seven final source hashes have clean X20 exit-0 receipts:

| Module | Receipt |
| --- | --- |
| `AspisRR176TouchKernel.lean` | `rr-r176-touch-kernel-4` |
| `AspisRR176Addresses.lean` | `rr-r176-addresses-4` |
| `AspisRR176TreeShape.lean` | `rr-r176-tree-shape-2` |
| `AspisRR176TreeFresh.lean` | `rr-r176-tree-fresh-2` |
| `AspisRR176TreeLaw.lean` | `rr-r176-tree-law-3` |
| `AspisRR176CampaignFresh.lean` | `rr-r176-campaign-fresh-2` |
| `AspisRR176Audit.lean` | `rr-r176-audit-1` |

The final audit imports the frozen new dependency closure and prints all
38 new theorem axiom sets. Only propext, Classical.choice and Quot.sound
occur; two supporting theorems require no axioms. The 11 earlier failed
attempts and their source hashes are retained in the receipts. The leaf
address proof was restructured around the named frame equation after a
reduction-depth failure and a heartbeat timeout; no limit was raised.
No unchanged successful compile was repeated. Earlier dependency objects
were reused. No package-wide, runtime or emitted-program replay was run.
Every scope retained the 8 GiB cap and zero swap; measured peak RSS and
wall times are recorded per attempt. No memory-killed attempt occurred.

Out of scope: OutsideTarget (11); FreshKS; the real program; any bit figure.
Status: target not yet established.

landing check exits 0
