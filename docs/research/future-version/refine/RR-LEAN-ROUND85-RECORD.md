# Round 85 — binding exclusion; unmatched-root deliverable NOT closed

Status: target not yet established.

The requested ONE unmatched-root inclusion is **not proved**. In particular,
this record does not claim that the new diagnostic refutes that inclusion
under HonestRunsClassified, or that a conditional proof is impossible. The
same-instance publication case and its operational composition remain open.
No new event, premise carrying publication/root equality, or changed observer
was introduced to obtain a closure claim.

First fetched origin and fast-forward merged origin/future-version, exit 0:
0769a21a4fb -> 6de6e0272f0. Read the complete root AGENTS.md, Round55's full
thirteen obligations and the Round84 lead review in RR-LEAN-ROUND21.md.
Client pin: aee17fea8c4c1a015fe04de70cef1a283be2519e. All new work is under
the two authorized directories; only the requested master-record append
modifies an existing file.

## PRIVATE-ATTEMPT is excluded by length

At the pin, prover.rs:255-258 constructs the outer input from the public
serialization, variant, and context. StateOnlyHidingContext::encode at
crates/aspis-core/src/state_only_hiding.rs:175-182 is exactly 81 bytes;
its width constant is at :97-98. The ASCII tag is 30 bytes. Thus the entire
input is 112 + public_bytes.length. Under Round84.SourcePublic, this is
0 modulo 4. Semantic absorbs have length 39+n with n=0 modulo 32
(r1_wire.rs:38-48); opening absorbs have length 38+n with n=0 modulo 32
(Round84.openingWidth and its accepted source citations). Their lengths
are respectively 3 and 2 modulo 4. They cannot equal the binding input,
regardless of a coincidence between the first 32 bytes and a transcript state.
There is consequently no fresh-answer hit to charge for these source-shaped
absorb pairs; Round79 need not be invoked for this exclusion. Arbitrary-width
absorbs outside that source grammar are not covered.

The model constructor is a function of public operands. Attaching its digest
and nonce operands to the actual public call remains the existing source
conformance obligation; no private seed is made public by this theorem.
Squeeze/advance exclusion and the other frame-family separations are reused
from Round84.frames_separate, not recompiled or claimed as new work.

Every citation used above is preserved as a numbered pinned-source excerpt
with a freshly checked git-show SHA256 in RR-LEAN-ROUND85-INPUTS.json.
The zk-72 paper trace at ~/aspis-lead-infra/from-zk72/MASK-RESULT-s1s3.md was
read and compared with Round83's snapshot. Its old text is unchanged; two
new lines append the already known corrections (binary parent 0x12, short
outer binding tag, separate reservation hasher). Current paper SHA256:
9860914814fc727884ee3b17f8fc606e8e42165fffa0154e93c5c6a17576c3bb.
Its incomplete cross-consumer audit is not used as a separation proof, and
its unrelated arithmetic claims are not re-established by this round.

## Observer audit encountered during the case-split work

The read enumeration and provenance classifier are reused, not reimplemented:
Instrumented.lean:20-41; Provenance.lean:38,57-60,143 and node_classification
at :419, revision 09c4d86b58c and the byte-identical mirror recorded in Round83.
The relevant additional detail is Instrumented.receivedRoots at :90-97:
EVERY Event.query answer is included, independently of the frame kind.
Provenance.SEvent.erase turns a structured commit into a leaf query followed
by a save (:58), and a buildNode into a node query (:59). Therefore the fixed
Round47.drawn.roots observer includes leaf and internal-node answers, not
only completed commitment roots.

Round54.RootsBuilt (AspisRR54RootsBuilt.lean:27-32) requires a BuiltRoot
marker for EVERY such value. Round84 retains this through H4. A complete
binary build with two leaf commits, one parent query and one parent completion
marker has a valid existing TreeBuild, but fails the per-call RootsBuilt body
if the left leaf answer differs from the parent answer. This is the compiled
pair_valid / leaf_answer_drawn / pair_fails_roots_body diagnostic. The
source_pair_exists guard discharges all shape and inequality premises using
two exact-width C1 leaves (480 value bytes, 32 salt bytes). Its depth is ONE,
not the accepted profile's height 18.

This exposes an observer/marker conformance question before a source-level
publication argument can be asserted. It is **not** a counterexample to the
full accepted experiment under the conjunction: the example explicitly
FAILS its RootsBuilt clause. It does not prove absence of Coll or
DuplicateHonestLeaf, and must not be used to declare the requested conditional
inclusion false. No whole-client source refutation is claimed either: this
round does not derive the instrumented whole client execution from Rust.
The new diagnostic alone is not a justification for changing the model.

Round84.first_leaf_own_tree returns this call's owning save, metadata, valid
build and treeBuilt marker. It does not return prior publication of a later
call's root. Round67.saved_coordinates equates instance/tree/position off
DuplicateHonestLeaf, not root fields. Round32.SavedRootUnique is local to one
completion trace; it is not a cross-call root-equality theorem. The needed
same-instance publication inference has not been derived here, including
under the remaining off-Coll/shared-address premises. This record does not
assert those premises cannot suffice. The all-query roots issue should be
reconciled by statement/source audit before relying on a possibly overly
restrictive honest-code premise to obtain a nominal root-route closure.
No edit to those accepted definitions is authorized or made here.

## Full statements, every hypothesis, and exact scope

All statements and complete proofs are numbered in
RR-LEAN-ROUND85-STATEMENTS.md; source AspisRR85PublicationBoundary.lean.
These are authored-model/local byte-helper results, not emitted-code
refinement, a security theorem or a release result.

| Theorem / source line | Every propositional hypothesis and result |
| --- | --- |
| public_binding_length / 18 | None. Exact 112+public-width equality for the existing constructor. |
| public_binding_not_absorb / 26 | SourcePublic x; payload.length=n; each arm's source row-shape premise. These are the source-width domain of Round84, not a new security premise. Excludes binding/semantic and binding/opening equality by length. |
| pair_valid / 67 | Both leaf root fields equal the parent root; ids agree; positions are 0 and 1; right address differs from left. These are explicit local binary-build data preconditions. Proves the existing TreeBuild.valid at empty history; it does not prove H4. |
| leaf_answer_drawn / 98 | None. The first leaf answer belongs to the fixed observer's roots for pairRun. |
| pair_fails_roots_body / 109 | Left leaf answer differs from parent answer. Refutes the per-call RootsBuilt body on exactly pairRun. No full accepted-context or source execution premise. |
| source_pair_exists / 133 | None. For any Public and base Leaf data, exhibits source-width leaves, valid depth-one build and failure of that body. No accepting execution or collision-free assertion. |

## Validation and receipts

Final exact-source X20 receipt: W/receipts/rr-r85-boundary-6.
Target AspisRR85PublicationBoundary.lean, revision
b1bcea8f6003e1f15c85e129f7103bc7d12ed9ce, SHA256
c47defa7c824620153fd22bcbc0668d8c70a12550b5fb439c019d712df6ae61d.
Exit 0, wall 2.03s, peak RSS 4442552 KiB, swaps 0. Command:

`FV_CAP_G=8 bash W/fv_slot.sh rr-r85-boundary-6 180 bash W/p0/rr/rr50-compile.sh AspisRR85PublicationBoundary b1bcea8f600`

W=/home/dombarker/project-offloads/future-version-20261111.
Flags lean -j1 -M7000 -DElab.async=false. LEAN_PATH is rr/objs-x20 first,
then the exact X20 rebuild roots, joint emission and Aeneas objects specified
by final/lean_path_verifier_bind.txt. Every attempt checked HOLD absent before
launch; wrapper checked again. One fv_slot scope at a time, MemoryHigh 6GiB,
MemoryMax 8GiB, MemorySwapMax 0; full admission/limits/time/stdout receipts
are in RR-LEAN-ROUND85-COMPILES.json. It retains all SIX attempts, including
four failed intermediate sources and the earlier clean intermediate source.
The recursion-limit failure in attempt5 was replaced with symbolic length
rewrites and a fixed prefix projection; no limit was increased.

All SIX final #print axioms results are clean: binding results use
[propext, Quot.sound]; the other four use
[propext, Classical.choice, Quot.sound]. No emitted external or other axiom.
No full or unchanged replay, Rust/Aeneas build, retired overlay, copied object
tree, Pool/X21 credit, key cleanup or wallet operation. Existing X20 dependency
objects are reused by reference, not claimed as newly validated.
Landing review is recorded in RR-LEAN-ROUND85-LANDING.json.

Obligation4 remains DONE at the Round64 lead-accepted conditional boundary.
Obligation8 remains OPEN, including the requested unmatched-root route. Prior-cut
coverage remains the next scheduled item after that route, not a result of
this round. Out of scope: obligations9-13; joins(2)/(3); the endpoint.
Next concrete deliverable: resolve the observer/marker correspondence question
without silently changing the accepted model, then derive the same-instance
root/publication step and compose the requested five alternatives on the actual
chronological run. This round is incomplete against the requested deliverable.
Status: target not yet established.
