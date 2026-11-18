# Round 86 — CORRECTION: completed roots, and exhaustive consumer re-check

Status: target not yet established.

The old honest-code premise is unsuitable for general source-shaped builds.
It is **not literally unsatisfiable on every positive-depth run**: the compiled
constant-oracle depth-one witness has two different source leaf inputs and one
parent input, with equal answers. The blanket statement “every depth≥1 build
fails” is false without an additional condition excluding these coincidences.
This audit preserves that counterexample rather than proving the false statement.
It is a per-call model witness, NOT a joint honest-code-conjunction satisfier,
not a `RootsBuilt code` conformance theorem, not an off-Coll witness, and not a
claim that the pinned client is covered by the old premise.

The generic depth-one result is sharper: `pair_roots_forces_left` proves that
old coverage on a one-completion binary build forces its left-leaf answer to
equal its full root. `leaf_parent_inputs_differ` proves those inputs differ.
`source_width_correction_separates` exhibits exact-width C1 leaves with a
complete existing `WellFormedTree`, unequal leaf/root answers, failure of the
old clause, and success of the corrected clause. Thus nonempty transcript-only
guards from earlier rounds cannot establish real-client applicability.
No actual-client execution refinement or probability statement is inferred.

Read the entire root AGENTS.md, round55's thirteen obligations and round85's
lead review. A newer lead note, inherited as fec788118917, was discovered during
this audit. It requires round86's correction/consumer re-check and assigns the
ONE joint real-source-call satisfier to round87. Its literal “any real tree
build” wording needs the qualification above. In accordance with that note,
**no honest-code premise is cited here as jointly satisfiable**. The height18
result below is explicitly a standalone corrected-clause guard, not round87's
joint result. No earlier accepted file is edited by this work; the master
Round86 append is explicitly requested. The inherited Round21 lead note is
preserved. No security-event change or protocol change is made.

Client pin: aee17fea8c4c1a015fe04de70cef1a283be2519e. Origin was fetched and a
merge invoked before source inspection. The final recorded refresh merge is
fc37369918dc1272c8c74a4c7861f4ee59047381, incorporating origin/future-version
at dc859bbfb60dc662ab3baf1344dea2f1f53be50a, exit0. Final ancestry contains the required origin target. The exact client sources
used in rounds84/85 were freshly hash-checked with git-show at this pin;
RR-LEAN-ROUND86-INPUTS.json records them. Instrumented.receivedRoots:90-97
collects every query answer; Provenance.SEvent.erase:58-59 includes structured
leaf/node queries. Those fixed observers remain byte-for-byte unchanged.
No pinned emitted source was used or modified, and no emitted refinement is
claimed by this audit.

## Before / after, with unchanged security events

Before (accepted Round54, retained historically):

```lean
RootsBuilt code := ∀ seed x h H,
  let call := (eval (complete h.table H) (code seed x h)).2
  ∀ root ∈ (Round47.drawn x h call).roots, BuiltRoot call.privateRun root
HonestCodeWellFormed2 code := Round50.HonestCodeWellFormed code ∧ RootsBuilt code
```

After (NEW Round86 definitions; accepted files remain intact):

```lean
CompletedRootsBody x h r := ∀ root, BuiltRoot r root → RootRead x h r root
RootsBuilt' code := ∀ seed x h H,
  CompletedRootsBody x h (eval (complete h.table H) (code seed x h)).2.privateRun
HonestCodeWellFormed2' code := Round50.HonestCodeWellFormed code ∧ RootsBuilt' code
HonestCodeWellFormed3' code := HonestCodeWellFormed2' code ∧ Round68.SavesStructured code
HonestCodeWellFormed4' code := HonestCodeWellFormed3' code ∧ Round77.TranscriptChained code
HonestRunsClassified' code := HonestCodeWellFormed4' code ∧ Round84.HonestReadsClassified code
```

Completed roots are selected by THIS call's treeBuilt markers. RootRead checks
the actual received root answer and the matching root query (height-zero leaf
or positive-height indexed node). It is not an unchecked marker annotation.
Filtering old observed values by “has BuiltRoot marker” while asking only for
the same marker would be tautological and admit no violator. This definition
keeps the meaningful answer/marker consistency check. On the retained valid
builds, `wellformed_completed` proves it; `h2_corrected_iff` proves H2′ is
equivalent to the retained Round50 honest-code predicate. The new clause is
therefore redundant with validity, rather than an unproved all-answer coverage
claim hidden in the honest premise. `completed_violator` rejects a height18
completion with no root query. It is a malformed-marker diagnostic.

The observer `Round47.drawn`, `Round47.own`, ReusedAccept, Coll, Outside2,
DuplicateHonestLeaf, all probability laws and all mass terms are UNCHANGED.
In particular an arbitrary drawn answer is STILL not necessarily a completed
root. No theorem silently replaces its carrier or security event. The lost
all-answer-to-completed-build bridge is exactly why six consumers need rework.
This is a CORRECTION of an honest-code premise, not a security-event change.

## Standalone symbolic height18 guard and its limits

AspisRR86ProfileGuard defines a postorder complete binary C1 event generator,
with leaf position recurrence 2*i / 2*i+1, absolute child pointers, one final
completion at height n, and a parallel TreeBuild n. Every generated leaf has
the exact C1 tag, value width480 and salt32. `profile_leaf_count` proves the
parallel build has 2^n leaves; `profile_build_source` proves every leaf's source
width. `profile_length` proves the event count by symbolic recurrence.
`profile_marker` and `profile_completed` prove the actual full-root query and
completion at their symbolic positions. `height18_completed` instantiates the
generic theorem at n=17, without expanding the height18 tree or a large numeral.
Cache hits are included through the uniform-table induction; no collision-free
claim is made. No validity/provenance fact is assumed as an input of the final
height18 theorem (only x/base/root DATA are arguments).

This guard establishes CompletedRootsBody for the explicit symbolic height18
run. It does not establish generic whole-tree WellFormedTree for that generator,
provider/log correspondence, a real full prover call, the transcript chain and
openings in that call, or any whole H2′/H4′/classified conjunction. Those are
not silently inferred from a marker or a TreeBuild type. Round87 owns the joint
nonempty source-call satisfier required by the lead. The existing cheap
transcript/mask/empty guards remain diagnostics only and do not count for it.
The separate depth-one source witness DOES prove existing full bidirectional
WellFormedTree and WellFormedCommit and evaluates a genuine three-query Program.

## Every accepted RootsBuilt consumer in rounds62–85

RR-LEAN-ROUND86-CONSUMERS.md lists **all 21** theorem names, original source
file:line, their COMPLETE original statements (every hypothesis), the exact
compiled dependency path to RootsBuilt, and the corrected status/replacement.
RR-LEAN-ROUND86-CONSUMERS.json is the machine-readable form. The committed
AspisRR86ConsumerCensus imports every round62–85 module and scans 589 theorem
constants, following declaration types, definition bodies and theorem proofs.
It includes generated theorem constants. Private RR helpers are followed;
there are no private theorem declarations in the accepted source files.
The traversal need not enter older PVSim, Mathlib or emission modules, which
cannot refer to the later Round54 declaration. `rr-r86-census-2` is its receipt;
the inventory script verifies the 21 paths and renders the explicit table.
This is a reproducible declaration census, not a mathematical security theorem.

FIFTEEN consumers are re-proved under the corrected predicates, including the
source-width first-leaf bridge and Round77's queried-or-collision statement.
The latter uses only the retained transcript clause; its proof is replayed with
H4′, with the same provider, experiment, budget, accepted state and actual read.
The first-leaf bridge uses classification plus retained full-tree validity;
it is stronger than the original because firstness is unnecessary. Concrete
old positive toy guards transport forwards through old→new lemmas; negative
diagnostics are proved from the retained clauses, without assuming old H4.
No implication is used backwards.

SIX need rework, and are NOT re-established with H2′/H3′:

- Round62.accepted_recovery_residual;
- Round64.accepted_first_definer_cases;
- Round65.accepted_all_labels;
- Round69.accepted_positions;
- Round70.accepted_carrier;
- Round71.accepted_cap.

Their old formal statements/proofs are retained as historical conditional
results. Their applicability after premise correction is not established.
“Needs rework” does not claim that each corrected statement is false. They
require reconstruction of owning-build coverage/alignment for the arbitrary
root from the unchanged all-query observer, then their dependent association,
coverage/carrier/cap chain. No new hypothesis carrying that missing conclusion
is introduced. The audit does not repair those six as an extra deliverable.

## Every new statement and hypothesis

RR-LEAN-ROUND86-CLAIMS.json indexes all **43** theorem statements with their
full binders and file:line. RR-LEAN-ROUND86-STATEMENTS.md contains all five full
numbered sources and proofs. These are authored-model/local helper results;
none is emitted-code refinement, a composed security theorem or a release claim.

RootsAudit establishes the two depth-one cases, full tree/commit validity,
input inequality and exact three-query evaluation. Its generic shape premises
are explicit leaf-root metadata, instance/position equations and differing leaf
inputs. The final source-width existential has NO propositional hypotheses.
`tree_implies_commit` takes only the existing full-tree validity predicate.
CompletedRoots establishes the before/after interfaces, implication from retained
validity, malformed-marker exclusion and corrected first-leaf bridge. The latter
retains the corrected conjunction, evaluated read and exact source width; it
adds no ownership callback or oracle condition. Old-to-new transports take the
old predicate explicitly and prove only the stated corrected predicate.
ProfileGuard's generic induction premises are the explicit uniform-table and
uniform-event invariants, proved internally for the final generator. No new
entropy, oracle-law, width, platform or publication assumption survives its
height18 theorem. ConsumerRecheck retains every original operational/data
hypothesis of the relevant consumer, with only the authorized predicate
replacement; the full indexed statements expose all of them. The strict
source-width correction existential has no propositional hypothesis.
No external contract or target trust fact is introduced or consumed.

## Validation and receipts

All fourteen attempts, including failed intermediate sources, exact commands,
source revisions and hashes, LEAN_PATH, fv_slot admission/cgroup limits, stdout,
exit, wall, peak RSS and swaps are in RR-LEAN-ROUND86-COMPILES.json.
Final exact-source X20 receipts:

| Target | Receipt | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | --- | --- | --- | --- |
| AspisRR86RootsAudit.lean | rr-r86-audit-6 | 0 | 2.26s | 4453684 | 0 |
| AspisRR86CompletedRoots.lean | rr-r86-completed-1 | 0 | 1.73s | 4440016 | 0 |
| AspisRR86ProfileGuard.lean | rr-r86-profile-3 | 0 | 2.49s | 4446132 | 0 |
| AspisRR86ConsumerCensus.lean | rr-r86-census-2 | 0 | 2.33s | 4462232 | 0 |
| AspisRR86ConsumerRecheck.lean | rr-r86-recheck-2 | 0 | 1.86s | 4446096 | 0 |

Every compile used `FV_CAP_G=8 bash W/fv_slot.sh <attempt> 180 bash
W/p0/rr/rr50-compile.sh <module> <source_revision>` with W the specified host
workspace. The wrapper runs lean -j1 -M7000 -DElab.async=false. The path is
rr/objs-x20 followed by the exact X20 roots in final/lean_path_verifier_bind.txt.
HOLD was checked before each launch and again by the wrapper. One capped scope
at a time; MemoryHigh6GiB, MemoryMax8GiB, MemorySwapMax0. Smallest changed audit
first; correction then its dependent profile/rechecks. Census imports accepted
objects by reference, without rebuilding their modules. Overlay has only lane
outputs; no retired overlay or copied object tree. All43 final #print axioms
results use only propext, Classical.choice and Quot.sound. Census has no new
mathematical theorem. No new external axiom occurs.

One recursion-depth failure on a 480-byte list was corrected by symbolic
List.length_replicate/length_cons, without raising any limit. Other intermediate
failures were namespace, constructor-case and syntax elaboration errors. They
are preserved as failures and not counted as clean evidence. No memory kill,
full manifest, unchanged regression, Rust/Aeneas/SBF build, Pool/X21 claim,
wallet operation, key deletion or cleanup occurred. Existing X20 imports are
reused evidence, not newly replayed. Landing review is separately retained in
RR-LEAN-ROUND86-LANDING.json; it cannot establish the missing joint satisfier
or accepted-root chain.

Obligation4 is **not done under the corrected premise**: its accepted Round64
consumer is one of the six requiring rework. Its old theorem remains a theorem
under its old antecedent; that is not corrected-premise/source applicability.
Obligations5–7 likewise retain historical conditional results but their accepted
root-derived applications require the rechecks listed above. Obligation8's
corrected transcript and first-leaf bridges survive; root descent/publication,
selection, prior-cut coverage and actual client conformance stay open.

Out of scope: obligations9–13; joins(2)/(3); the endpoint. Next deliverable per
the lead note: round87's ONE nonempty joint source-width honest call containing
positive-height trees, structured saves, the transcript chain and openings,
proving the WHOLE corrected conjunction. Then reconstruct the six root consumers
without restoring the false all-query-root premise.
Status: target not yet established.
