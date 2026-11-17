# Round 81 — honest-child ownership STOP

Status: target not yet established.

The requested unmatched-root inclusion is NOT established. No event, honest
premise, target, or probability metric is changed. This is a model statement
audit and a compiled local diagnostic, not a full accepted-context
counterexample and not a proof that the requested inclusion is false.

## Exact obstruction

The lead's split needs more than call-locality: it needs the earlier honest
reader to belong to a structured owning tree/instance. That implication is
false for the currently retained honest-code predicate. An honest call can
read a salted-leaf address through an ordinary `opening`, without making any
save or publishing any root. It has no structured owning instance to compare
with the later tree's instance. Reading the `Leaf.instanceId` operand does not
turn that event into a structured save or into a published root.

The diagnostic uses the actual `VisitTrace.invoke` and `Operational.track`,
not a manually tagged `.ask` trace. It defines code which asks `l.address`,
then returns the exact replay of an ordinary opening annotated with the
received answer. It returns bottom. `opening_honest` proves ALL of
`HonestCodeWellFormed4` on EVERY history and oracle, including cache hits.
`honest_read_without_owner` proves its actual invoke has exactly one read,
with simulator origin, and one completed call whose drawn roots are empty,
whose structured saves are absent, and whose built roots are absent.

Why all clauses allow it:

- WellFormedCommit and WellFormedTree constrain commits/buildNode/treeBuilt;
  this run has none.
- RootsBuilt constrains `drawn.roots`. Instrumented.receivedRoots collects
  query events and omits opening events (Instrumented.lean:90–99).
- SavesStructured forbids ordinary saves, not ordinary openings.
- TranscriptChained constrains challenge inputs; a salted leaf address is
  never a challenge input (`leaf_rejects_challenge`).

This falsifies the local inference "honest read implies a structured owning
instance or published root" even under H4. It does not establish that this
local run can be embedded in the full accepted reuse context with every
provider, joint-law and budget premise. That stronger counterexample is NOT
claimed. In particular no collision-free accepted-root counterexample or
failure of the release security target is inferred from this diagnostic.

## Call-locality and existing-event audit

`AspisRR26OperationalVisits.lean:29–32` defines invoke as the entire tracked
code block lifted with simulator origin, followed by its completion visit.
`AspisRR57OperationalLedger.invoke_linear` (:75) attaches this block to the
original call under the existing provider/joint-law premises and equates its
raw reads with the actual invoke log. `AspisRR61SourceTags.tags_invoke` (:46)
attaches its simulator tags; `operational_tags` attaches them to the actual
experiment. These are call-block locality facts, not instance-ownership facts.
The new actual-invoke theorem directly checks locality in the diagnostic.

`Round59.first_location` (AspisRR59DefinerLocation.lean:62) explicitly retains
ordinary structured events as possible first definers. Its conclusion does
not promote them to commits. `ReuseAt` (Round56:97) requires LeafRead, which
requires a structured commit (Round56:86). DuplicateHonestLeaf requires two
HonestSave witnesses, each a structured commit (Round67:20–33). OutsideAt2
requires an adversary or sampler first read (Round80:24–32). The diagnostic's
simulator opening supplies none of those structured-save/origin witnesses.
No new event is introduced to absorb this case. No global absence of those
events, or of Coll, is claimed by the diagnostic.

Same-instance publication is therefore not derived, and different-instance
ReuseAt/DuplicateHonestLeaf is not derived, for this retained ordinary-reader
branch. Round79's fresh-prediction charge and Round80's leaf chronology are
reused as established results; neither supplies the missing read-to-owning-tree
association. Independence is not a deterministic substitute for that bridge.

## Full new theorem statements and hypotheses

File: `lean/refine/AspisRR81HonestChildAudit.lean`.

1. `opening_honest`, line 26:
   `(l : Leaf) : Round77.HonestCodeWellFormed4 (openingCode l)`.
   No proposition-valued hypothesis. The code, run and universal honest
   predicate are explicit above. Establishes a local authored-model satisfier;
   no emitted-code or client refinement.
2. `honest_read_without_owner`, line 61 (see exact numbered source in INPUTS):

```lean
theorem honest_read_without_owner (H : Bytes → State) (x : Public) (l : Leaf) :
    let T := invoke (openingCode l ()) x Provenance.empty.history
      (fun _ _ => Trace.done ())
    let z := VisitTrace.run H T
    z.1 = [(l.address,H l.address)] ∧ z.2.2.1 = [.simulator] ∧
    ∃ v, z.2.2.2 = [v] ∧
      (Round47.drawn v.publicInput v.history v.call).roots = [] ∧
      (∀ t q, ¬ Round49.Saved v.call.privateRun t q) ∧
      (∀ root, ¬ Round54.BuiltRoot v.call.privateRun root)
```

   H, x and l are arbitrary data parameters; no proposition-valued hypothesis.
   Establishes exact local interpreter behavior and absence of owning data;
   no accepted event, selector match, prior-cut coverage or mass bound.

Definitions `openingRun` and `openingCode` contain execution data only, no
security certificate or requested conclusion. There is no added premise.
Both theorems have #print axioms, exactly
`[propext, Classical.choice, Quot.sound]`. No emitted external axiom occurs.

## Validation and receipts

Merged origin/future-version first: merge exit 0, resulting head
9a55718b4b979081d68242f5c960a4269bde5152, remote parent
 e8b75f409f306d84814d64410f4437d758f51e32.
Client pin remains aee17fea8c4c1a015fe04de70cef1a283be2519e.
Root AGENTS.md, Round55's full obligation list, and the final Round80 lead
review were read. Inputs and source snapshots: RR-LEAN-ROUND81-INPUTS.json.

RR-LEAN-ROUND81-COMPILES.json retains BOTH attempts with full commands,
source revisions/hashes, exact X20 LEAN_PATH, stdout/axioms, time, RSS, swap,
admission and cgroup receipts. First attempt failed on a let-binder intro and
an incorrectly qualified theorem name; no failed proof is credited. Final:
`rr-r81-honest-2`, source revision 89966104446, exit 0, wall 1.74s,
peak RSS 4432912 KiB, swaps 0, MemoryHigh 6GiB, MemoryMax 8GiB,
MemorySwapMax 0. Source SHA256: 71b1be18907f55c3bb91e1745e86ff3497b636bfec3c228212d0ee328f1acd15.
Command: `FV_CAP_G=8 bash W/fv_slot.sh rr-r81-honest-2 180 bash W/p0/rr/rr50-compile.sh AspisRR81HonestChildAudit 89966104446`.
Lean flags: `-j1 -M7000 -DElab.async=false`.
HOLD was absent before each launch and is checked by the compile wrapper.
One capped scope at a time; cached committed dependency objects reused by
reference in the existing fresh X20 overlay. No retired overlay, full replay,
Rust/emission build, resource increase or unchanged rerun. Landing review is
RR-LEAN-ROUND81-LANDING.json. Model-side X20 credit only; no Pool/X21 credit.

## Handoff

Obligation 4 remains DONE at the Round64 lead-accepted conditional model
boundary; this does not close the later unmatched-root route in obligation 8.
The requested honest-child deliverable remains OPEN at the ordinary-reader
ownership/publication bridge. Next deliverable: derive this bridge from the
existing actual accepted context, or obtain a source-justified design ruling
for the ordinary opening branch. Do not assume the desired ownership or
publication conclusion in a new premise. Then prove same-instance publication,
different-instance event routing, and compose the unmatched-root inclusion.

Out of scope: obligations 9–13; joins (2) and (3); the endpoint. Q_S remains
explicit honest sampler work. No S0, Q_S=0, salt entropy or numeric k claim.
Status: target not yet established.
