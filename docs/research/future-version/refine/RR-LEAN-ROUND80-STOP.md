# Round 80 — widened Outside; descent stops at the origin/source bridge

**Partial deliverable. Part (a) is established. Part (b), the requested
root-first-definition ⇒ widened Outside OR Coll, is NOT established.**
The proved tree induction below is strictly weaker. This is a source/premise
STOP and a local diagnostic, not a full accepted-context counterexample and
not a declaration that the requested theorem is false.

Merged origin/future-version FIRST, exit 0: branch 324dcb8a2ef to merge
26e54f16518, remote parent 4dd7674a9de8373c4f08fb2369d53d92731d68e1.
Read /Users/dominic/ZK/AGENTS.md completely, the complete final Round79 lead
review in RR-LEAN-ROUND21.md, and Round55's thirteen obligations. Client pin
**aee17fea8c4c1a015fe04de70cef1a283be2519e** retained. No Rust, emission,
Aeneas library, key or wallet operation. These are authored MODEL results;
there is no source-to-model refinement or composed-security credit.

## Before / after: same event widened, not an additional event

Old definition remains byte-for-byte unchanged in AspisRR56SemanticEvents.lean.

```lean
-- Before: Round56.OutsideAt z v id t address
∃ event l i answer, LeafRead z v event t l ∧ l.instanceId = id ∧
  l.address = address ∧ i < readOffset v event ∧
  z.1[i]? = some (address,answer) ∧ z.2.2.1[i]? = some .adversary ∧
  ∀ j, j < i → ∀ av, z.1[j]? = some av → av.1 ≠ address

-- After: Round80.OutsideAt2 z v id t address
∃ event l i answer, LeafRead z v event t l ∧ l.instanceId = id ∧
  l.address = address ∧ i < readOffset v event ∧
  z.1[i]? = some (address,answer) ∧
  (z.2.2.1[i]? = some .adversary ∨ z.2.2.1[i]? = some .sampler) ∧
  ∀ j, j < i → ∀ av, z.1[j]? = some av → av.1 ≠ address
```

Outside2 uses exactly Round56.Semantic and its candidate, invocation, instance,
completed-root and accepted-opening restrictions. It replaces only OutsideAt
in the body. outsideAt_widen and outside_widen prove the two inclusions.
sampler_strict_widening gives the SAME planted salted-leaf receipt with sampler
first origin: new event true, old event false. outsideAt2_violator retains the
honest/simulator-only negative test. These are local event guards, not full
accepted executions. Other event arms and the existing Coll are unchanged.
No legacy theorem is silently reinterpreted as proving Outside2.

**Obligation 11 read-count correction:** before Q_H; after **Q_H + Q_S**, where
Q_S counts all honest-sampler oracle reads across the run. outsideReadCount
records this exact sum. The future epsilonOutside attachment must use this
sum in its read factor, together with its eventual target/entropy factors.
There was no existing proved epsilonOutside law to rewrite; none is claimed
now. Q_S is honest work charged on the attacker side, stays explicit, and is
not set to zero. S0 at HW-SPEC section 13 would be a separately checked source
fact permitting Q_S=0; no S0 conformance is claimed here. Obligation11 remains
OPEN and out of this round's proof scope.

## What the induction proves, and exactly where it stops

AspisRR80DescentAudit.leaf_before_root inducts over the EXISTING TreeBuild,
with its EXISTING valid predicate. It uses the same received root/child words,
literal node bytes, shared-log inclusion, consistency and total-first-read
budget as prior rounds. At each edge it applies
BinRawByteCollisionTargets.child_before_node against the SAME unrestricted
Coll. It proves, for EVERY member (j,l) of b.leaves:

```lean
l.address = buildAddress b ∨ Before v.1 l.address (buildAddress b)
```

The equality includes depth zero. For a nontrivial subtree the induction uses
strict child-before-node chronology. No large concrete tree is evaluated.
build_recorded supplies the actual root read and H(input)=received equation.
RootsBuilt/WellFormedTree can supply these build operands as in Round54/55;
this round does NOT claim an operational composition or accepted-witness event
inclusion. In particular it does not turn arbitrary leaves into accepted
openings: Outside2 still requires the aligned accepted address.

**Missing step:** Before constrains first indices, not origin tags. When a
child was read before the non-honest root definer, its first reader may itself
be honest/simulator-origin. Then no fresh prediction has been identified and
OutsideAt2's origin disjunction is not available. The actual two-read
VisitTrace guard origin_does_not_descend records this precise local branch:
simulator reads a, sampler uses H(a) in both node children, root first read is
sampler, child first read is simulator. Its only branch precondition is the
inequality of leaf and node addresses. It asserts neither valid completed
honest calls nor an accepted forgery nor absence of Coll. Consequently it is
NOT a counterexample to the full requested theorem. It does refute inheriting
origin tags from parent to child as a generic inference.

The existing honest predicates do not specify how leaf salts depend on pc j,
nor a distribution/coupling of pc and nc. Leaf.salt is a State data field;
TreeBuild.valid checks metadata, event pointers and received values, while
RootsBuilt checks completion. H4 adds structured saves and transcript chains,
not salt sampling. The deterministic operational theorems take arbitrary nc
and pc. They must not be read as asserting that a sampler cannot match a
salted address. Prior honest first definitions require their own actual
source/instance analysis; they are not silently charged to Outside or Coll.
No Reuse or DuplicateHonestLeaf arm was inserted into the requested conclusion.

## Exact independence Prop and guards (not an assumed repair)

AspisRR80DescentAudit.lean:94 defines:

```lean
def SamplerProverIndependent {Tape Note Prover : Type} [Fintype Tape]
    (note : Tape → Note) (prover : Tape → Prover) : Prop :=
  ∀ a b, mean (fun t => if note t = a ∧ prover t = b then (1 : ℚ) else 0) =
    mean (fun t => if note t = a then (1 : ℚ) else 0) *
    mean (fun t => if prover t = b then (1 : ℚ) else 0)
```

Here mean is the existing uniform finite mean. For whole execution tapes the
intended arguments would be the whole nc and pc projections, not a selected
post-observation salt. This Prop is stated for audit only, never assumed by a
new security theorem. Satisfier: independent Bool×Bool coordinates. Violator:
the same uniform Bool coordinate used for both. Both are nondegenerate finite
tapes. honest_predicate_does_not_supply_independence pairs the actual H4
empty-code satisfier with the violating projections; it is explicitly an
empty-root premise diagnostic. independent_coins_can_coincide proves equality
of the two independent Bool coordinates still has probability 1/2.

Thus this record does **not** claim that unconditional independence is either
proved necessary or sufficient for the deterministic descent. It cannot imply
pointwise salt disjointness. A source salt-generation/non-disclosure attachment
tied to HW-SPEC K2/E1'', and the treatment of prior honest definitions, remain
unproved. Adding independence as a hypothesis, or assuming every earlier leaf
definer is non-honest, would not be a completed proof under the brief. STOP
rather than assert either missing bridge. The next deliverable is the exact
source/coin-to-salted-leaf bridge and honest-defined-child classification,
followed by the requested accepted-address Outside2-or-Coll descent.

## Full statements, all hypotheses and scope

RR-LEAN-ROUND80-STATEMENTS.md contains full numbered sources/statements.
Each result below is model mathematics or a local diagnostic, not refinement.
No new hypothesis is added to H4, provider, joint law or a security endpoint.

| Result | File:line | Every Prop premise / what it proves |
| --- | --- | --- |
| outsideAt_widen | AspisRR80Outside.lean:38 | Old OutsideAt branch; inclusion in OutsideAt2, discharged by destructing its unchanged witness. |
| outside_widen | AspisRR80Outside.lean:44 | Old Outside branch; inclusion in Outside2 on the same candidate. |
| sampler_strict_widening | AspisRR80Outside.lean:51 | None; strict local widening on planted salted-leaf data. |
| outsideAt2_violator | AspisRR80Outside.lean:71 | None; honest-only local observation fails the new event. |
| build_recorded | AspisRR80DescentAudit.lean:24 | Containing-log consistency, replay shared-log Sublist, existing b.valid; actual root receipt and H equation. These are the existing build/log interfaces, not source laws. |
| leaf_before_root | AspisRR80DescentAudit.lean:48 | Same consistency/inclusion/valid, total-first-read bound, absence of existing Coll, membership in b.leaves. All are the deterministic branch/build interfaces; concludes chronology ONLY. No origin, entropy, freshness or Outside conclusion. |
| independence_satisfier | AspisRR80DescentAudit.lean:104 | None; product-coordinate independence. |
| independence_violator | AspisRR80DescentAudit.lean:113 | None; diagonal-coordinate dependence. |
| honest_predicate_does_not_supply_independence | AspisRR80DescentAudit.lean:122 | None; H4 empty-code guard and diagonal dependence coexist. |
| independent_coins_can_coincide | AspisRR80DescentAudit.lean:131 | None; independent equality mass=1/2 on four elementary outcomes. No actual salt mass claim. |
| origin_does_not_descend | AspisRR80DescentAudit.lean:141 | address ≠ nodeAddress (H address) (H address), the exact two-read branch discrimination; yields actual origin/index receipts ONLY. |

All remaining binders are data, or the finite-type instance for mean. None
carries the requested root-to-event conclusion. The independence guards are
not probability statements about the pinned client.

## Validation and receipts

RR-LEAN-ROUND80-COMPILES.json retains ALL EIGHT capped attempts, exact argv,
expanded X20 LEAN_PATH, source revision and SHA256, exit, wall time, peak RSS,
swaps, scope/admission/memory receipts and every #print axioms output.
RR-LEAN-ROUND80-INPUTS.json pins final sources, merge/client/environment and
read-only model source snapshots. RR-LEAN-ROUND80-AXIOMS.json retains all
ELEVEN final top-theorem audits. Every final theorem uses exactly
[propext, Classical.choice, Quot.sound], with no external or other axiom.

Final exact-source compiles:

| Receipt W/receipts/ | Target | Revision | Exit | Wall s | Peak RSS KiB | Swaps |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| rr-r80-outside-2 | AspisRR80Outside | eabc6d95487 | 0 | 1.75 | 4425376 | 0 |
| rr-r80-descent-6 | AspisRR80DescentAudit | 69ad89c056c | 0 | 2.55 | 4448404 | 0 |

W=/home/dombarker/project-offloads/future-version-20261111.
Each command: FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 180 bash
W/p0/rr/rr50-compile.sh MODULE REV; wrapper invokes lean -j1 -M7000
-DElab.async=false with rr/objs-x20 FIRST, then the recorded X20 rebuild path
(sha256 f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2).
HOLD absent before EVERY launch, checked both externally and by wrapper. One
8GiB MemoryMax / 6GiB MemoryHigh / zero-swap scope at a time; reservations
admitted. No memory kill or raised limits. Lane footprint59MiB. Existing X20
objects reused by reference; no retired overlay or copied tree. Eight attempts:
three clean (one intermediate source), five elaboration failures retained,
not credited as validation. Failures: ambiguous identifier, namespace/parser
and Read rewrite elaboration, and tiny finite-sum guard simplification.
No package-wide, frozen-manifest, Rust/Aeneas/SBF or unchanged regression ran.
No emission is newly imported; X20 model credit only, no Pool/X21 credit.
review_landing.py is recorded separately in RR-LEAN-ROUND80-LANDING.json.

Obligation4 stays **DONE (Round64, lead accepted)** for its original semantic
first-definer interpretation. This new obligation8 root/publication branch is
not retrospectively claimed as part of that closure. Obligation8 stays OPEN.
Out of scope: **obligations9–13 (apart from the required obligation11 read-count
record); joins(2) and(3); the endpoint; prior-cut coverage.**
Status: target not yet established.
