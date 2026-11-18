# Round 126 — adaptive prefix audit; obligation 12 remains OPEN

The ONE requested deliverable is **not established**. This round proves valid
full-cache-fresh per-prefix kernels, and a counterexample to identifying
never-non-honestly-queried with freshness in Round104's stopped cache. It does
not prove either complete adaptive semantic-event bound, their campaign sums,
or epsilon12 through Round123. Obligation12 is NOT marked DONE.

Initial `git fetch origin` and `git merge origin/future-version` exited0;
fast-forward736ed565cc8 to9c8e4960323. Read /Users/dominic/ZK/AGENTS.md
completely, including security1–8; Round55's full thirteen-item list; and the
Round125 lead review in RR-LEAN-ROUND21.md. Client pin unchanged:
`aee17fea8c4c1a015fe04de70cef1a283be2519e`. New files only except the
expressly requested Round126 append to RR-LEAN-20261116.md.
No model, event, Rust, pinned emission, Aeneas or library is edited.

## Exact results and all hypotheses

All public theorems are in `AspisRR.Round126`, file
`lean/refine/AspisRR126PrefixAudit.lean`. Every complete statement, definition,
and proof with line numbers is reproduced in RR-LEAN-ROUND126-STATEMENTS.md.
These are local mathematical/oracle-interpreter theorems, not client-source
refinements, semantic-event mass theorems or a composed security theorem.

| Theorem / line | Establishes | Every Prop hypothesis and justification |
| --- | --- | --- |
| fresh_answer_domination / 26 | An arbitrary adaptive continuation's received-answer test at one fresh address is dominated by a uniform State test. | `fresh : t address = none`, the mathematical precondition of Round102.presample_cell. This is NOT assumed of the target's historical labels. |
| fresh_window_bound / 49 | One full-cache-fresh label and prefix-fixed parsed stored bytes: mass <=55815/2^256. | `fresh` as above; `parsed`, actual parseSummed success, exactly the Round125 parser precondition. |
| fresh_family / 106 | Union over B targets <=B times the uniform answer-test mass. Addresses may coincide; no independence premise. | Every target absent from the full table; same uninstantiated mathematical freshness precondition. |
| fresh_read_bound / 136 | SuffixMatch received-answer union <=B/2^256 for an arbitrary adaptive continuation, q fixed at its prefix. | Full-cache freshness for each target. SuffixMatch is defined EXACTLY as bytes label = Round123.seedSuffix q. This is NOT the semantic terminal-preimage event. |
| fresh_submission_bound / 159 | SuppliedLabel received-answer union <=55815*B/2^256 for arbitrary adaptive continuation and prefix-fixed stored bytes. | Full-cache freshness for each target and actual parseSummed success. No assertion that historical hidden leaf labels satisfy freshness. |
| cached_answer / 180 | Reading a cached address returns its cached label with mass1. | `cached : t address = some label`, a cache-state equality, not a secrecy or mass premise. |
| honest_only_before_cut / 192 | The two-query trace's strict prefix consists of exactly one simulator-origin read, with its actual answer. | None. H, address and probe are arbitrary data. |
| stopped_honest_cached / 200 | Round104.stopAt at index1 on Round104.materialize of that trace has cached the simulator answer. | None. |
| stopped_honest_point_mass / 209 | The SAME stopped residual remembers that answer with mass1. | None. |
| proposed_uniform_bound_fails / 218 | A cached-answer read does not have mass <=55815/2^256 for its actual value. | Only the explicit cache-state equality, established by stopped_honest_cached for the diagnostic trace. |

The private lazy_mono and lazy_sum lemmas are linearity/monotonicity kernels;
only lazy_mono's pointwise score inequality is assumed, as its defining
mathematical precondition. They are not assumptions of any semantic-event
claim. The final public results have no unproved law, secrecy, independence,
event-inclusion, source-realization or requested-mass hypothesis.

## Precise obstruction to the specified transfer

The lead's proposed argument says a hidden label is uniform given the prefix
because its input has never been non-honestly queried. Round104's prefix is
stronger than that information set: stopAt installs EVERY preceding answer,
including simulator-origin queries, and materialize retains their full log.
The new trace audit uses those exact existing interpreters. At the cut there
has been no adversary/sampler read, yet the honest answer is cached and the
residual's corresponding point probability is1. This disproves that general
full-prefix uniformity implication. It does NOT disprove the complete
Candidate/Instance-bound MissingLabelSHA2 mass target or instantiate an
accepted forgery, provider, law, sampler or client execution.

In the target event, Round56.LeafRead explicitly records the historical
owning leaf read and its received label in z.1. Hidden means absent from the
Round56.Visible same-instance union; it does not erase that owning read from
the full table. A submission after this read therefore cannot obtain the
required freshness from never-non-honestly-queried alone. The point-mass audit
must not be presented as an adversary learning that entire private prefix.

Round102's Q22 domination applies to squeeze cells still ABSENT at the
selected earliest cut, with its deterministic linkage separately proved.
Its presampling equality permits arbitrary adaptive continuations, but does
not remove already cached honest leaf answers or establish a public-view
noninterference law. Round123's exact SeedGuess hop separates salt-derivation
coordinates from shared byte reads; it does not supply that additional
hidden-label/public-view transport. No extra independence or freshness
premise is introduced to cover this gap. No false-obligation STOP is claimed
for obligation12 itself.

To finish the requested deliverable requires a proved public-observation
hiding/resampling transport for hidden historical leaf cells (retaining
honest tree computations, replies, cache hits, rejected/aborted work and the
same events), or a different unnormalized argument integrating out their
honest read history. It must identify each semantic window/preimage witness
with the appropriate charged submission/read and justify the counts. Simply
assuming this transport would carry the missing obligation in a hypothesis.

Still UNPROVED, with all constants explicit:

    B = 16*S_h*3*2^18
    epsilon12 = C(B,2)/2^256 + k*55815*B/2^256
                + (Q_H+Q_S)*B/2^256 + Pr[SeedGuess].

Round124's DuplicateHonestLeaf birthday theorem under SaveInventory and
Round123's exact hop and separate SeedGuess charge
`(Q_H+Q_S)*16*S_h/2^256` are reused unchanged, with their original source/law,
layout, ledger, count and same-experiment attachments still required. Neither
these new kernels nor scalar addition discharges those attachments. No
Q_S=0 assumption, altered event, weakened target or endpoint credit is used.

## Validation

Only the smallest changed module was compiled, on the X20 environment.
Final SHA256 `1a450b42b59f73344a73252fd5ffb72d9ba6ea6c333376755d603a2117183240`;
source revision `d0706f6fa2d14de20dff887a7807f2de85766847`.
All ten final #print axioms outputs are exactly
`[propext, Classical.choice, Quot.sound]`. No external axiom occurs.

| Attempt | Exit | Wall | Peak RSS KiB | Swap | Verified source revision |
| --- | ---: | ---: | ---: | ---: | --- |
| rr-r126-prefix-1 | 1 | 0:02.45 | 4442792 | 0 | 2df9fbcc6ec |
| rr-r126-prefix-2 | 0 | 0:02.75 | 4445104 | 0 | 4a33a50b6d4 |
| rr-r126-prefix-3 | 1 | 0:02.74 | 4446788 | 0 | f3455f42f48 |
| rr-r126-prefix-4 | 1 | 0:02.69 | 4447972 | 0 | abdc0721bbb |
| rr-r126-prefix-5 | 1 | 0:02.82 | 4447668 | 0 | df6d4a0ad39 |
| rr-r126-prefix-6 | 0 | 0:02.70 | 4456816 | 0 | d0706f6fa2d |

RR-LEAN-ROUND126-RECEIPTS.json retains every exact command, source hash,
verified source revision, argument supplied to the runner, X20 LEAN_PATH,
stdout, time log, exit and resource receipt. Attempt1 accidentally supplied
`b107placeholder` as the runner's revision argument; the collector verifies
its exact SHA256 against committed source2df9fbcc6ec and explicitly records
the mismatch. That failed attempt is not validation. All subsequent revision
arguments match their committed source. Attempt2 was successful on an earlier,
smaller source; only attempt6 validates the final module.

Failures were namespace/monotonicity/elaboration problems. Recursion-depth
failures on concrete State decision-instance comparison were replaced by
explicit predicates, score extensionality and symbolic arithmetic. No limit
was raised, no job was memory-killed, and no larger cap was used. Failed
attempts' incomplete axiom audits are retained only as failure evidence.

Before every launch HOLD was checked. Every compile used FV_CAP_G=8 through
fv_slot.sh and `lean -j1 -M7000 -DElab.async=false`, one capped no-swap scope
at a time. Existing X20 compiled dependencies were reused by reference; the
retired objs overlay was excluded. No unchanged successful compile, complete
manifest/package, Aeneas, Rust, SBF or runtime regression was run. No X21 or
Pool-dependent refinement credit is claimed. Landing review is recorded in
RR-LEAN-ROUND126-LANDING.json.

Obligation4 remains DONE at its Round90 lead-accepted conditional authored
operational-model scope. Obligation12 remains OPEN. Out of scope:
obligations11–13 beyond this attempted obligation12 deliverable; joins(2)/(3);
the endpoint; Rust conformance. Next deliverable: the missing hidden-history
transport, then both exact adaptive event sums and the unchanged-event hop
composition. Status: target not yet established.
