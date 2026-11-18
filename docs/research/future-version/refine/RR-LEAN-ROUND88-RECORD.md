# Round 88 — structural obstruction; requested deliverable remains open

Status: target not yet established.

The requested core and corrected Round62.accepted_recovery_residual were NOT
established. No replacement theorem is presented as their rework. Obligation4
is NOT DONE. The old six results remain historical. This record reports a
proved structural obstruction and an uncompleted counterexample candidate;
it does not assert that the full accepted-experiment obligation is false.

## Inputs and scope

Read /Users/dominic/ZK/AGENTS.md completely, round55's thirteen obligations,
round86 correction and round87 lead review in RR-LEAN-ROUND21.md. FIRST fetch
and merge origin/future-version: 1576e6fd504 to 619216aad9c, fast-forward exit0.
The independently added endpoint precondition fe1a434d02c appeared afterwards
and is preserved. Client pin aee17fea8c4c1a015fe04de70cef1a283be2519e.
RR-LEAN-ROUND88-INPUTS.json freshly verifies the pinned source SHA256 values
and records model hashes. No Rust, emission, library, model definition, old
proof, event, observer or mass changed. Only the requested master-record
append modifies an existing file.

## The specific unresolved case

Write a completed binary height19 build as B = node j A C R, with A and C
height18 and A.root = S distinct from R. Serialize the two children and their
parent, with only the full tree's treeBuilt marker. All saved leaves retain
instance id, tree kind, root metadata R, and the full tree's absolute positions.
The left subtree's starting index is 2*0 = 0, so its leaf positions are
0 through 2^18-1, EXACTLY the accepted verifier's index domain. The full
completion does not require a completion marker for A.

The compiled diagnostic proves, for every leaf of A, a recorded 18-slot path
at its ORIGINAL position, whose fold is S; it also proves no BuiltRoot S when
all marker values are R and S differs from R. Thus the earlier alignment
argument cannot simply apply build_alignment to the full completed tree:
its root is R, while the accepted-path root would be S. Applying it to A
provides a subtree route, not the requested completion for S.

HonestRunsClassified' retains existential build heights. SourceLeaf restricts
leaf tag and payload width, not the number of leaves. WellFormedTree validates
internal nodes by membership in a completed build, not by requiring a marker
for EACH subtree. Transcript ownership attaches its C1 root to a completion,
but does not constrain every other tree's height or identify every drawn
answer with that C1 root. The pinned client DOES have LEAF_BITS = 18
(multiproof.rs:17-18); this is not installed as an honest-code height premise.
Round87 establishes a joint satisfier at height1, not a universal upper bound.

Distinct leaf inputs do not themselves give DuplicateHonestLeaf. That event
requires two distinct (instance,tree,position) coordinates sharing the SAME
leaf input (AspisRR67DuplicateHonestLeaf.lean:24-32). In the candidate above,
leaves can use distinct salts throughout the full height19 tree. Authenticating
a subtree against the same saved leaves creates no additional honest save
coordinate. Likewise, using S as the result of its OWN node query is not an
equal-answer-at-distinct-input collision.

These observations identify a counterexample CANDIDATE, not a compiled
counterexample to the full requested theorem. In particular this round has
NOT instantiated a code satisfying the WHOLE corrected conjunction at height19,
a provider and joint law for that code, an accepted NEW-statement forgery
whose reused root is S, or a single observation off BOTH existing bad events.
The structural diagnostic MUST NOT be cited as supplying those witnesses.
No false-obligation ruling or protocol finding is claimed.

## Exact results and every hypothesis

Full statements/proofs with numbered lines: RR-LEAN-ROUND88-STATEMENTS.md.
All four results are LOCAL MODEL structural lemmas. They are not emitted
source helpers, source-to-model refinements, security theorems, or the core.
All data binders appear in the statements file; EVERY Prop premise follows.

* left_valid_zero, AspisRR88SubtreeObstruction.lean:18: valid is the exact
  TreeBuild.valid predicate for a height19 node at index0. It yields the
  left child's validity at index0 with the SAME full-root metadata. This is a
  generic mathematical helper premise, not an added honest-code hypothesis.
* left_subtree_paths, :27: consistent is equality of each shared-log answer
  with H; valid is the preceding parent's validity; member selects a leaf of
  its left child. These are generic log/build/member premises. It yields an
  existential Path (slots 18 l.position), fold equal to A.root and all its
  fullTrace inputs recorded in the same shared log. It assumes no acceptance,
  marker, root coverage or first-definer classification.
* only_full_root_marked, :48: markers states that every actual completion
  marker has value R; different states S differs from R. These are explicit
  serialization/value helper premises. It proves absence of a marker for S.
  It does not prove those premises from HonestRunsClassified'.
* height19_diagnostic, :57: consistent, parent valid, markers and different
  as above. It combines no BuiltRoot S with ALL the left subtree's recorded
  18-slot paths. It neither assumes nor proves ReusedAccept or either bad
  event's complement. It introduces no honest-code predicate or contract.

No assumptions were discharged from the requested operational theorem. No
new assumption is offered to make it compile. In particular no height bound
or subtree-completion callback was silently added to that theorem.

## Validation and receipts

RR-LEAN-ROUND88-COMPILES.json contains the ONLY compile, including full raw
receipts, command, X20 LEAN_PATH, admission/cgroup information and audits.
Target AspisRR88SubtreeObstruction.lean, committed source
 d3a0c7aa80719852620d524658c8387f3d552a06,
SHA256 7ddb7e265016e368b1b52f876ab8cc86e63c6ecdea1920a78281e44b013f9e0d.
Receipt W/receipts/rr-r88-subtree-1: exit0, wall1.66s, peak4432408KiB, swaps0.
All four #print axioms outputs contain ONLY propext, Classical.choice,
Quot.sound. No emission external axiom appears.

The display-only revision argument was accidentally 63PLACEHOLDER; the
collector explicitly records that mistake and verifies the actual stdout
SHA256 against the committed source at d3a0c7aa807. No evidence is silently
relabeled and no unchanged compile was repeated to repair metadata.

HOLD absent before launch and rechecked by wrapper. One 8GiB/no-swap scope,
lean -j1 -M7000 -DElab.async=false. Existing X20 objects reused BY REFERENCE;
retired overlay not used. No package/manifest replay, Rust/Aeneas/SBF build,
large numeral evaluation, raised resource limit, or wallet operation.
RR-LEAN-ROUND88-LANDING.json records review_landing.py separately.

## Remaining work

Resolve this height19 candidate before claiming the all-answer core: either
prove its exclusion from ALL retained operational premises, or instantiate a
full accepted new-statement counterexample off both bad events and seek an
explicit source-faithful premise correction. A likely source attachment to
investigate is a syntactic upper bound of18 on completed builds; it has NOT
been adopted here and would need its own joint satisfiability and conformance
checks. Then prove the core and re-establish Round62 on top, followed by the
other five historical consumers in later rounds.

Out of scope: obligations9-13; joins(2)/(3); the endpoint. Obligation4 remains
open, as do5-8 and the statistical/source attachments. Status: target not yet
established.
