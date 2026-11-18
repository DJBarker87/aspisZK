# Round 130 — cached-parent routing audit (partial; requested closure unproved)

The earlier-parent prediction branch is proved to imply the EXISTING Coll.
The requested full routing and FreshCoverage are NOT established. There are
two statement/interface gaps in the proposed route, documented below. No
accepted-game counterexample or false security bound is claimed. Attachment
and epsilon12 are not claimed. This is one partial routing deliverable.

Merged origin/future-version FIRST, fast-forward d2ebf3b0169 to aa9a061c0a9.
Read /Users/dominic/ZK/AGENTS.md completely, security sections 1–8, Round55's
thirteen obligations, and the full Round129 lead routing. Client pin unchanged:
aee17fea8c4c1a015fe04de70cef1a283be2519e. X20, no emission import or edit.
New files only except the expressly requested master-record append.

## Claims, statements and assumptions

Full statements, exact lines and SHA256 are in RR-LEAN-ROUND130-STATEMENTS.md.
All three results are model/local log theorems; none is a source refinement
or a composed security theorem. Source: AspisRR130RoutingAudit.lean.

1. :19 earlier_parent_collision: on a consistent same-oracle log with TOTAL
first-read budget Q, if a recorded child answer equals a specified child of
a recorded parent input and the child was not first read before that input,
then BinCombinedMerkleCollision.Coll iv Q v. Premises: consistency and budget
are the inherited Round79/80 collision interface; childRead, parentRead,
answer and notEarlier are the branch receipts being classified. No new law,
origin, freshness, or conclusion-bearing contract is assumed. This handles
both child slots. It proves the earlier-read branch, not the full cached-parent
trichotomy or extraction of receipts from the actual honest invocation.

2. :41 parent_not_leaf_preimage: for EVERY calls, Leaf l, left, right, answer,
UnseenPreimage calls [(nodeAddress left right,answer)] l.address l is false.
No Prop premise. Leaf address begins with 0x10 and node address with 0x12.
This includes left=l.label or right=l.label: containing a label does not make
the input that label's salted leaf preimage. Only a tiny byte inequality uses
decide. This is a material-body separation, not absence of MissingLabelSHA2
on a complete accepted observation.

3. :55 actual_first_parent_fresh_but_universal_coverage_false: for every source
leaf at position0 and any source tree kind, Round129's finite singleton
baseline has a fresh owning address AND the selected one-label run has a
fresh first bottom parent, yet the exact universal Round128 two-run coverage
premise is false. SourceLeaf is the inherited source framing/width domain;
position0 selects the explicit finite diagnostic. No cache-coverage,
no-bad-event, entropy, execution-join or probability premise is assumed.
The counterfactual zero-label run reads the retained cached zero/zero parent.
The whole height18 continuation remains intact. This proves only freshness
of the actual FIRST parent, not a good-event full honest run.

## Why the remaining route does not follow yet

The later non-honest branch in the lead sketch is an input containing a
hidden label. The EXISTING Round64.PreimageAt instead requires ALL of:
actual and terminal acceptance, Candidate/Instance through Semantic, a
historical owning leaf, and a TERMINAL salted-leaf query equal to that leaf's
address. Round64.UnseenPreimage explicitly requires that address and answer
in the supplied reads. A sampler/adversary node query supplies none of those
terminal/candidate/address witnesses. The compiled separation shows the
single node read cannot itself be the asserted preimage witness. Another
terminal leaf query could establish the semantic event, but its derivation
is still owed. This is not a proof that the complete disjunction is false;
it is a precise missing implication in the proposed proof. No event was
widened to silently count hidden-operand node queries as salted preimages.

The honest-build descent also remains unproved here. Round80's chronology
lemma derives first-definition ordering, not the asserted association of
EVERY cached honest node with another completed build and distinct save
coordinates. That association and the descent to DuplicateHonestLeaf must
be established from the actual classified inventory; no contract carrying
that conclusion was added.

Even a pointwise routing theorem would not directly supply Round128's exact
coverage hypothesis: that hypothesis quantifies over ALL v,w and ALL answer
branches at every fresh read. An actual-run no-bad-event condition does not
exclude counterfactual bad substitutions. The new finite diagnostic makes
this quantifier distinction explicit, without claiming that its all-zero
array is collision-free or an actual client history. A stopped/killed
coupling with explicitly charged bad branches is the next appropriate
interface to prove; it is not an application of the unchanged universal
FreshCoverage theorem. No transport is used to bound its own routing loss.

Non-circularity audit: Round124 supplies a duplicate bound under SaveInventory;
Round125 supplies parser/window accounting; Round126 supplies per-prefix
kernels under actual full-cache freshness. They do not yet directly bound
the above hidden-operand query event or turn the already-cached hidden label
into a fresh target. Calling those kernels a direct mass bound for that
routing event would assume the missing attachment. No epsilon12 composition
or numerical improvement is asserted.

## Validation and receipts

RR-LEAN-ROUND130-RECEIPTS.json preserves all attempts, stdout, exact argv,
full LEAN_PATH, source revision/hash, admission, limits, memory events,
wall/RSS/swap and #print axioms. The read-only collector is
RR-LEAN-ROUND130-COLLECT.py. No successful-source replay was repeated.

Each launch checked HOLD, then used FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 120
bash W/p0/rr/rr50-compile.sh AspisRR130RoutingAudit REV. W is
/home/dombarker/project-offloads/future-version-20261111. The wrapper checks
HOLD again and uses lean -j1 -M7000 -DElab.async=false with
LEAN_PATH=W/p0/rr/objs-x20:$(cat W/p0/rebuild-x20/final/lean_path_verifier_bind.txt).
Sources were committed before transfer through a .new file and rename.
Compiled dependencies were reused by reference, never copied. One lane scope
at a time, MemoryHigh6GiB/MemoryMax8GiB/MemorySwapMax0; no pressure/OOM events.

| Receipt | Source revision | Exit | Wall seconds | Peak RSS KiB | Swap |
| --- | --- | ---: | ---: | ---: | ---: |
| rr-r130-routing-1 | 8caa00102c9 | 1 | 2.39 | 4409632 | 0 |
| rr-r130-routing-2 | 2faead40196 | 1 | 2.29 | 4411580 | 0 |
| rr-r130-routing-3 | 9eeb89787df | 0 | 2.36 | 4423016 | 0 |

First failures: namespace resolution, update-lemma spelling/proof layout,
then direction of node-frame rewriting. Replaced proofs, unchanged caps.
Failed elaboration sorryAx output is retained only as failed evidence.
Final source SHA256 0a5f28cef89a43b82a236092366b2446c6a600b373da606fcdb54dbd32c622c2.
Final axioms: earlier_parent_collision and parent_not_leaf_preimage use
[propext, Classical.choice, Quot.sound]; the coverage diagnostic uses
[propext, Quot.sound]. No emission externals or added axioms. No package-wide,
manifest, Rust, Aeneas, SBF or arithmetic release gate ran. No large numeral
or recurrence was reduced. review_landing.py is recorded separately.

## Handoff

Established: earlier-parent prediction implies existing Coll, literal node
versus salted-leaf preimage separation, and fresh actual first parent together
with failure of universal counterfactual coverage. Full cached-parent routing,
off-event FreshCoverage, honest-history attachment and epsilon12 remain open.
Obligation4 stays DONE at the Round90 accepted conditional authored-model
scope; no mass obligation closes. Out of scope: obligations11–13 beyond the
expressly requested epsilon12 work; joins; endpoint; Rust conformance.
Next deliverable: prove the exact semantic inclusion for later non-honest
node queries (or obtain authorization for an explicit event extension), the
honest-cache build association/descent, then a bad-event stopped coupling
whose losses are bounded without using the desired label transport.
Status: target not yet established.

Round130 landing review: review_landing.py HEAD origin/future-version exit0,
reviewed d0b5a593c93 after the final successful fetch/merge (unrelated State
files only; no Round130 Lean or dependency changed). Both review receipts
are in RR-LEAN-ROUND130-LANDING.json. Reports1/1 exact-source clean X20
compile, no unsound constructs, raised limits, missing hashes, successful
source sorryAx, co-author lines or out-of-lane paths. Only non-additive
landing change is the authorized master append. No X21/Pool credit.
Records only after final compilation; no unchanged proof replay.
Full requested routing/coverage and epsilon12 remain unproved.
Status: target not yet established.
