# Round 74 — obligation 8 design-gap stop

17 November 2026. Base and merged origin/future-version:
784081d4a2dcc6c601c9d5e9df8cdbeeeca41734 (fast-forward from 0d2536b6366).
Client pin aee17fea8c4c1a015fe04de70cef1a283be2519e.

**STOP under principle (2) of the round-73 lead review.** No existing charged
route has been identified for every sampler first definition of an accepted
reused challenge. Obligation 8 is NOT complete. This is a statement/interface
finding, not a proved accepted-context counterexample, nor a claim that an
inclusion is mathematically false. No event, premise, count or model changed.
No new theorem is asserted. The required route must be resolved before claiming
a pre-answer candidate attachment with Q_H+1 payment.

## Statements audited

Paths below are relative to lean/refine/. Exact source hashes and declaration
line numbers are in RR-LEAN-ROUND74-INPUTS.json.

* AspisRRGame.lean:82: `NewStatement r :=
  r.2.1.forgery.statement ∉ r.2.1.queried`.
* AspisRRRootSplit.lean:23: `ReusedAccept produced r _ :=
  r.2.2 = true ∧ NewStatement r ∧ Reused produced r`.
  Reused means a successfully parsed final stored proof has a committed root
  among produced roots. Neither definition restricts the origin of the first
  challenge definition, nor asserts prior-cut coverage.
* AspisRR56SemanticEvents.lean:137: `Owned D z :=
  Semantic D z (fun p q kind _ id _ => OwnedAt z p q kind id)`.
  OwnedAt uses Covered at `z.2.2.2.length`, the TERMINAL call inventory.
  Semantic binds the actual candidate and completed historical instance.
  Owned has no first-origin discriminator and no prior-cut condition.
* AspisRR56SemanticEvents.lean:97,105: ReuseAt requires a different-instance
  honest LEAF first definition; OutsideAt requires an ADVERSARY first
  definition of an owning salted LEAF address. Neither is the event
  “a sampler first defines a transcript challenge input”. In particular,
  OutsideAt cannot be inferred from the name “outside” in Round57's ledger.
* AspisRR64MissingLabelSHA2.lean:44: the event is the original supplied-label
  recovery event OR the accepted verifier's unseen honest LEAF preimage
  recovery. It does not charge an arbitrary transcript sampler read.
* AspisRR67DuplicateHonestLeaf.lean:29: the event requires two structured
  honest saves with different coordinates and the same leaf address.
  A sampler challenge read supplies neither witness. Collision remains
  exactly BinCombinedMerkleCollision.Coll, not an origin label.

## Principle (2): existing routes and the missing one

An unchanged whole honest transcript has the same statement. Since game
prove/prove_h records that statement in queried (AspisRR26OperationalVisits.lean:
42–63), an unchanged replay is excluded by NewStatement. This is a direct
statement audit, not a newly compiled exclusion theorem. Reusing one challenge
answer does NOT imply replaying the whole statement/transcript. No such
implication was added. Honest/simulator first definitions therefore cannot
all be dismissed by the whole-transcript observation alone.

Owned is the existing event that can describe fully covered accepted reuse.
Routing a case to Owned does not make it a paid adversary first definition,
and does not prove the rare prior-coverage event needed to bound Owned.
At the honest challenge query, the same call's subsequently returned openings
are not yet in beforeCalls. Thus calling the case Owned is not by itself a
solution of principle (3) or a justification of epsilonCoverage.

The round-23 observer-fixed collision route is specifically
`ParsedAttachment.final_simulator_hit_collision`
(AspisRR23ParsedSeparation.lean:20). Its conclusion is Collision, but its
premises include supported positive simulator call, SourcePathsFixed,
DecoderPathsFixed, consistent complete combined log, TOTAL first-read budget,
selected final site inside that simulator call, AND
`fresh : ∀ root ∈ parsedRoots input.stored,
root ∉ (drawn x h ow.1).roots`.
It is not an unconditional observer-fixed replay event. For a root reused from
that call this fresh premise is unavailable; for a sampler read there is no
simulator-call/site witness in the first place. SourcePathsFixed
(AspisRR23Targets.lean:68) quantifies over simulator calls, not sampler code.
No fresh-root premise is imported into the reused-root branch.

The concrete missing route is sampler first definitions. In
VisitTrace.game, sample has type
`Nat → Seed → Program Bytes State Public`; prove_h runs its reads with origin
sampler BEFORE invoke. No condition in that definition excludes challenge
inputs. Round72.paid filters ONLY adversary origins. Existing
OperationalOrigins.sampler_read_retained (AspisRR25OperationalPaidMass.lean:70)
retains an arbitrary read with zero hashCalls; sampler_start_is_unpaid (:83)
conditionally puts a Start into the unpaid complementary hit branch even with
no simulator queries. These are LOCAL diagnostics: they assert neither
acceptance nor ValidSample nor a forgery. They cannot be promoted to a full
accepted-context counterexample. They do establish why the complementary
origin branch cannot simply be called simulator work or paid work.

No existing accepted-event clause excludes sampler first definitions merely
because of that origin; none of the six charged event definitions classifies
one merely because of that origin. An additional semantic argument may still
route such accepted cases into an existing event. That argument and its
source conditions are currently missing. This is the design gap being
reported, rather than silently assuming sampler query-freedom, origin
separation, transcript equality, prior coverage, or a new charged event.

## Principles (1) and (3) deliberately not claimed

No selector was added after the mandatory stop. Round73.first_transcript_query
attaches a first definition to a strict log cut but does not decode an instance
from its input. A correct future selector must use input and pre-answer
published-root history, including transcript-prefix transport if the immediate
challenge input contains a chained state rather than literal root bytes.
Matching to the accepted witness after the answer is insufficient. An unmatched
root has NOT been routed to Outside or Collision here: those definitions need
the actual leaf/collision witnesses described above.

Round69.Available' is exactly visible instance/position membership before a
specified call cut. Round73.opened uses beforeCalls; its cap is already proved.
There is no equality of terminal and prior inventory. Round72.later_inventory
is the existing local diagnostic against such an equality, not an accepted
counterexample. Principle (3)'s all-22 prior-cut transport remains open.

## Validation, unchanged assumptions, and next deliverable

Records only. No Lean source changed, no compile launched, no host reservation
made, no pinned emission used or modified. No new theorem/hypothesis/axiom,
so no new theorem statement or #print axioms receipt exists. X20 is the required
next proof environment; zero new X20 compiles are claimed. Existing round-73
receipts are reused only as evidence for its previously accepted claims:
RR-LEAN-ROUND73-COMPILES.json and RR-LEAN-ROUND73-LANDING.json (2/2 clean X20
sources). No unchanged proof regression was repeated. Source-hash inspection
receipts: RR-LEAN-ROUND74-INPUTS.json. Landing tool receipt is separate.

Retained dependencies: honest-code well-formedness, provider/joint law,
source-opening budget, sampler/source and ownership attachments. None is
strengthened to solve this gap. Obligation 4 remains DONE (round64 accepted).
Out of scope: obligations 9–13; joins (2) and (3); the endpoint.

Next deliverable requires a lead design resolution for non-adversary first
definitions, particularly sampler: supply an existing-event semantic inclusion
or an accepted-event exclusion justified by current source facts. If neither
holds, an explicit approved change with before/after events and corresponding
mass obligations is needed. This record makes no such change.
Status: target not yet established.
