# Round 93 — same-instance cross-call publication STOP

Status: target not yet established.

The ONE requested unmatched-root theorem is NOT established. STOP at the
same-instance branch of round81: an earlier honest first reader has an owning
completed tree, but equality of its instance/tree/position with the later
accepted build's leaf has not been shown to imply equality of their roots.
Consequently publication of the ACCEPTED root before f has not been derived.
This is a statement/interface audit, not a full accepted-context counterexample,
not a proof that the requested inclusion is false, and not an impossibility
claim. No event or premise is changed. No replacement theorem with an extra
root-equality/publication hypothesis is offered.

Fetched origin and merged origin/future-version FIRST, fast-forward exit0:
9d8e3dd9c93 -> e14dbccdb13e31fe6b7b22f81cc958f03d1628cc. Read the complete
/Users/dominic/ZK/AGENTS.md, round55's thirteen obligations and round92's lead
review in RR-LEAN-ROUND21.md. Client pin is unchanged:
aee17fea8c4c1a015fe04de70cef1a283be2519e. The honest precondition inspected
is Round89.HonestRunsClassified (corrected H4', source widths AND heights18),
not the historical all-drawn-answer RootsBuilt conjunction. X20 evidence only.

## Exact branch and missing inference

Write z for the actual VisitTrace observation, f for the non-honest query cut,
and R for the accepted committedRoot. In the earlier-defined-address branch,
round89.accepted_drawn_core (AspisRR89OperationalCore.lean:36) supplies a
completed owning build of R in an actual invocation, or the existing Coll.
Round80.leaf_before_root supplies order of the owning tree's leaf inputs off
Coll. It does not preserve origin along edges.

Consider the honest first-reader branch after call-locality places that
reader in an earlier completed invocation w before f. The corrected bridge
Round86.first_leaf_own_tree_corrected (AspisRR86CompletedRoots.lean:85), applied
through Round89.retained (AspisRR89SourceHeights.lean:45), supplies:

- a structured ownLeaf m in w, a valid complete build b and treeBuilt marker;
- target leaf l.address = m.address and equal received labels;
- b.root = m.root and validity at m.instanceId, ownTree, m.root.

The later owning build gives l.instanceId = id and l.root = R. Off
DuplicateHonestLeaf, Round67.saved_coordinates
(AspisRR67DuplicateHonestLeaf.lean:77) gives ONLY

    (l.instanceId, t, l.position) = (m.instanceId, ownTree, m.position).

The surviving case is therefore the same instance, same tree, same position,
same unhashed leaf address and received label, in DIFFERENT completed calls.
The earlier bridge's root remains m.root. The needed next inference is

    m.root = R

or a different proof of the minimal prior-match conclusion

    ∃ w ∈ f.beforeCalls,
      R ∈ (Round47.drawn w.publicInput w.history w.call).roots.

Neither has been derived. The latter is the drawn-root match needed here;
this record does not substitute successful-reply publication or a new observer.
A shared leaf does not identify its other siblings or the full leaf vector
of another completed build. Equal height18 alone does not provide those data.
No assertion that a differing-root pair extends to the complete accepted
experiment is made.

## Audit of the retained premises and existing arms

Leaf.address is a function of tag, payload and salt only
(LeafInstance.lean:25); it contains neither root nor instance. The coordinate
explicitly omits root (AspisRR67DuplicateHonestLeaf.lean:22-31). Thus address
and coordinate equalities do not themselves identify m.root with l.root.

TreeBuild.valid (AspisRR50TreeCoverage.lean:38) ties each build's leaf root
fields to THAT build's root. WellFormedTree (:63) quantifies over one returned
SRun; its exact save inventory and valid completion do not identify roots in
two different calls. Round89.SourceHeights (:23) fixes each completion's
height, not equality of roots across completions. The owning-build core's
conclusion ranges over the full invocation list; it contains no f or prior
publication conclusion. Its correct completion result is not promoted to one.

ChronologicalProviderFixed (AspisRR23Execution.lean:14) equates reads, returned
log and final table and bounds the call. ConditionalTableLawFixed (:22) is
JointLaw (AspisRR23Carriers.lean:29), a per-input/history joint distributional
identity. Neither statement includes cross-call root identity for an id.
CommitmentId has attempt and tree fields (:62); no predicate in these
preconditions equates that attempt field with a unique immutable cross-call
build. No source-attachment fact about that identity is silently assumed.

Round32.SavedRootUnique (AspisRR32ImmutableCompletion.lean:12) would equate
roots of saves of an id within ONE completion trace. ImmutableCompletion32
(:20) imposes that per returned trace. It is not a cross-call theorem, and is
not a conjunct of Round89.HonestRunsClassified, provider or joint law. Adding
global root consistency as a new hypothesis would add exactly the missing
source fact rather than close this deliverable on the requested premises.

For this surviving branch, the two available equal-address saves have equal
coordinates, so they do not supply DuplicateHonestLeaf's required coordinate
inequality. Their same id does not supply ReuseAt's required different id
(AspisRR56SemanticEvents.lean:97). A simulator first reader does not supply
OutsideAt2's adversary-or-sampler first-origin condition
(AspisRR80Outside.lean:24). The branch already has an earlier definition, so
Round79.prediction_into_collision (AspisRR79FreshPrediction.lean:32) cannot
be applied just from the absence of prior publication: it requires absence
of Before for a recorded parsed target. No distinct-input equal-output pair
has been derived from this leaf sharing. These observations identify missing
witnesses; they do not prove global negations of those events.

Round85.public_binding_not_absorb (AspisRR85PublicationBoundary.lean:26)
settles the separate binding/absorb overlap by source lengths. It does not
identify roots of two owning calls. The different-instance saves can supply
the duplicate-coordinate witness; that does not resolve the same-instance
branch. Per the brief's STOP instruction, no further composition or prior-cut
coverage work is claimed after locating this unrouted case.

## Validation and evidence

RR-LEAN-ROUND93-INPUTS.json records the merged source revision, SHA256 and
numbered statements for the audited sources, complete root instructions,
round55 obligations and lead-review excerpts. It hashes the reused round79,
80, 85, 86 and 89 compile receipts and includes round89's axiom audit. Existing
clean X20 results are reused only to establish the scope of available lemmas;
no unchanged replay is run or credited as new validation.

There is NO new Lean source, theorem, theorem hypothesis, compile attempt,
#print axioms result, formal release result or host job. Accordingly no new
wall/RSS/swap measurement or compile receipt is invented. The required
smallest-file-first/HOLD/cgroup rules are not triggered by a record-only STOP.
No emission, Rust, model event, generator or historical Lean file is edited.
No wallet/key operation. Landing hygiene is recorded in
RR-LEAN-ROUND93-LANDING.json; a record-only 0/0 Lean check is not proof of the
requested theorem. Only the explicitly requested master-record append is
non-additive.

Obligation4 remains DONE under round90, accepted by the lead. Obligations1-7
retain their recorded conditional scopes; obligation8 remains OPEN. Out of
scope: obligations9-13; joins(2)/(3); the endpoint. No source conformance,
provider/joint-law implementation instance, new law or mass is claimed.

Next deliverable: resolve exactly the same-instance cross-call root identity
and prior drawn-root publication inference from the existing accepted context,
or obtain an explicit source-justified premise ruling and its required
conformance work. Then compose the requested unmatched-root alternatives.
Prior-cut coverage remains scheduled after that route, not established here.
Status: target not yet established.
