# P2-SEM round 8

Merged origin/future-version first (merge revision recorded by the compile
receipts), from fd5c712c20c. Read /Users/dominic/ZK/AGENTS.md completely.
The host check_env.sh passed all four pinned source hashes. No Rust,
emission, library, model, or AspisSemB-prefixed file was edited.

## P2-SEM-B interface requested

`AspisSemanticModelInputs.lean` defines only coordinate abstractions of native
inputs. `semanticPublic` includes all corrected binding fields (pool,
deploymentDomain and destination); it does not assert validity or replace the
protocol model. `semanticOpenings` and `semanticDigestGroup` are ordinary
coordinate/model expressions.

The exact hypothesis name and shape consumed by `semantic_packed_refines` is:

```lean
(SemBFact_public_digest_packed :
  ∃ digests : Array aspis_core.field.QM31 2#usize,
    public_digest_packed p o s = .ok digests ∧
    (∀ j, CanonQM31 (arrayAt digests j)) ∧
    (∀ j : Fin 2,
      absQM31 (arrayAt digests j) = semanticDigestGroup p o s j))
```

Here `semanticDigestGroup p o s g` is exactly

```lean
R0P.poseidonPackingFormula
  (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
  (fun k : Fin 4 =>
    R0P.publicDigestLanes (semanticPublic p) (semanticOpenings o)
      (R0P.copySelectorRow (absSelectors s))
      ⟨4*g.val+k.val,by have := g.isLt; have := k.isLt; omega⟩)
```

This is a named open implementation fact explicitly authorized by the split,
not a trust axiom and not proved in this lane. Its producer must supply the
canonical public/transition domain needed by the digest kernel. The consuming
packing theorem takes the instantiated fact explicitly and does not silently
claim it for arbitrary malformed public inputs.

Status: target not yet established.

## Scalar finish and digest insertion

`lift_base_refines` proves canonical lift into the existing exact tower.
`scalar_finish_refines` proves the complete literal asset/withdrawal scalar
segment, including all four row selectors, public base lifts, scalar variant
selection, add_preweighted and both padding slots. Its hypotheses are canonical
asset/amount, high/low selectors, opening z and destination array. These are
arithmetic domains, not assumed values or assumed source success. All machine
addresses (44, 508, 460, 1010) are proved exact on both supported word widths.
The public amount unwrap is pure pinned-library code; no contract is added.

`packed_add_cell` proves one bounded native read/add/write;
`digest_insert_refines` proves the literal two-word insertion at packed
cells 21 and 22. Only canonical source/destination arrays and the bounded cell
index are required. This does not prove the digest kernel assigned to SEM-B.

The scalar module passes attempt scalarfinish-5 (10.11s, 4,180,740 KiB RSS,
0 swaps). The insertion module passes digestinsert-7 (4.83s, 4,166,172 KiB
RSS, 0 swaps). Each theorem's audit lists only propext, Classical.choice,
Quot.sound. Earlier attempts are retained as failed diagnostics in COMPILES;
none is represented as verification evidence. No memory failure occurred.

## Complete native packing composition

`semantic_packed_factor` is a whole-emitted-domain equality to literal source
segments. It preserves outer aborts/divergence and native ordering; it assumes
nothing about kernel success. `semantic_packed_refines` composes the complete
schedule, path, value, occupancy, digest insertion and scalar finish. It proves
actual success, canonicality of all 24 packed cells and exact equality to
`semanticPackedValue`, with the SemBFact_public_digest_packed hypothesis above.

Retained hypotheses: CoreArraySliceOps.arrayMap (HM-D), TrustedStd.rangeClone,
canonical high/low selectors and the three opening arrays, canonical public
asset/amount, and exactly the authorized SEM-B digest fact. No PlatformWord64,
Booleanity, assumed semantic_packed success, or assumed packing result occurs.

The result is a source-to-local-tensor refinement, not yet the equality to
R0P.SemSource.scalarLaneAt/R0P.semanticPackedLane: the source schedule and path
marginal selectors still need identification at the native point selectors.
This distinction is explicit in the declaration documentation and is not
hidden inside the result name. Attempt packed-2 passed (12.56s,
4,135,748 KiB RSS, 0 swaps). Its axioms are the standard three and the pinned
array.map and Range.clone externals; the same applies to the source factoring
where those calls occur identically. Existing contract rows are reused.

`semanticPublic` deliberately retains the corrected binding suffix. An initial
compile against the corrected model rejected omission of pool,
deploymentDomain and destination; modelinputs-2 includes them and passed.
The read-only x6 source alone is not the corrected environment's Public type.

Status: target not yet established.

## Point-selector construction and schedule marginal bridge

The following additional obligations are now proved (full statements and exact
file:line references are in P2-SEM-ROUND8-STATEMENTS.md):

- `selector_split_refines`: complete descending in-place binary split, including
  the zero-index exit. PreparedInv is the existing arithmetic channel invariant;
  the other premises are canonical input cells, N≤64 and 2*index≤N. Address
  subtraction/doubling/increment are proved exact on both supported widths.
- `selector_expand_loop_refines`: complete actual iterator, including exhausted
  and out-of-range iterator exits. Premises: canonical coordinate slice and
  source array, N≤64 and len*2^(remaining coordinates)≤N. The output is the
  exact symbolic coordinate recurrence, not an assumed selector value.
- `selector_expand_refines`: actual zero initialization, write of ONE and whole
  iterator on 0<N≤64 and 2^(coordinate count)≤N. This bounded helper theorem
  makes no whole-emitted-domain claim for arbitrary invalid helper dimensions.
- `point_selectors_refines`: actual prefix-six/suffix-four slices and complete
  boxed_at_point construction. Only canonicality of the ten point coordinates
  is assumed. Both arrays are canonical and have the exact source recurrence.
  Both helper dimension domains are discharged at these actual callers.
- `selector_bitWeight_succ`, `selector_bitValue_append`,
  `selector_bitFactor_zero`, `selector_expand_append`, `selector_expand_bits`:
  pure symbolic algebra connecting the recurrence to the existing MSB-first
  R0P.SemDegree.bitWeight, with zero outside the active prefix. No field value
  is concretely normalized. Index/parity numeral proofs concern only bounded
  addresses, not field recurrences or generated tables.
- `point_selectors_model`: actual boxed_at_point succeeds canonically and its
  abstraction equals copySelectors (selAt actual_point). Its row function
  equals selAt actual_point on every Fin 1024 row. Only point canonicality is
  assumed; no Booleanity, partition-of-unity or selector identity is a premise.
- `high_sum_model`: generic model algebra under an explicit arbitrary high
  coordinate identity; this is not an endpoint assumption. Its bounded sum
  precondition is start+count≤64. `point_schedule_model` discharges the high
  identity using point_selectors_model and proves both source schedule arrays
  equal the unchanged R0P scheduleInitial/scheduleAbsorption. Its premises are
  canonical point coordinates and the actual successful boxed_at_point call,
  needed to identify that caller's s. No canonical opening/public hypothesis
  is needed for this pure formula comparison.

All these declarations audit with only propext, Classical.choice and Quot.sound.
The source loop/constructor results are bounded source-helper refinements;
the bit-product identities are model algebra. point_selectors_model and the
schedule comparison do not by themselves prove composition_parts or hsem.

## Validation, dependencies and limits of this round

P2-SEM-ROUND8-COMPILES.json retains every attempt's exact target/argv,
LEAN_PATH, source SHA256, launch revision, exit status, wall time, peak RSS,
swaps, cgroup limits/admission and complete stdout (including axiom audits).
P2-SEM-ROUND8-FINAL.json selects one clean successful attempt for every final
source hash. Launch revision f1c8e705e65 is the merged workspace parent; the
source SHA256 identifies the working content checked, not a claim that this
content was already committed at that parent.

The overlay comes first, corrected bind objects precede env/x6, and other
lane caches are referenced. Because Lean selects the first contracts directory,
the overlay now has reference symlinks to the corrected bind contract objects;
no object tree was copied. The dependency inventory follows those symlinks.
P2-SEM-ROUND8-DEPENDENCIES.json checks 368 refinement sources (including the
landed reader/relation-input closure), all with matching cached source hashes.
Reused objects are not represented as newly rebuilt.

The focused final audit AspisSemanticRound8Audit passes audit-1: exit 0,
3.95s wall, 4,460,648 KiB peak RSS, 0 swaps. It prints 30 own declarations and
the reused landed DigFact_readers and DigFact_relationInputs. The latter are
checked at their exact types, including the full Guard and exact Context.
P2-SEM-ROUND8-AXIOMS.json maps every printed pinned external to its existing
trust row. No successful new declaration has sorryAx, ofReduceBool or an
unapproved non-emission axiom. No limits were raised, no memory kill occurred,
and no unchanged full regression or package/frozen-manifest replay ran.
The final environment check again passes all four emission hashes; lane
footprint is 72,385,806 bytes, below 3 GB.

Remaining in task 1: combine the now-proved marginal/schedule identities with
the window algebra to identify semanticPackedValue with the exact existing
scalarLaneAt packing. The full native composition is proved, but this final
model packing identity is not yet claimed. The assigned digest producer is
retained as the exact SemBFact_public_digest_packed hypothesis above. No
AspisSemB-prefixed source was written or edited. No copy window, pattern,
active-mask, endpoint tensor-basis or finish kernel was proved. The ordinary
point-expansion constructor is used for this lane’s marginal-selector bridge.
No additional SemB hypothesis has been used to carry a P2-SEM-owned conclusion.

Tasks 2–4 remain open: complete composition_parts and terminal_parts (including
the copy consumer's SemB facts), carried fields and EquationEndpoint, then the
exact transcript-linked hsem. The landed DIG producers are available and audited;
no extra DigFact_guard or relation-input hypothesis is introduced. No model-
domain counterexample was found. The next deliverable is the model window-
packing identity, followed by the composition consumer.

Status: target not yet established.

## Landing review and corrected-environment catch-up

Ran read-only from /Users/dominic/ZK/.worktrees/future-version:
`python3 -I /Users/dominic/aspis-lead-infra/review_landing.py 57e0cb2288f`.
The review finds 101/101 Lean sources with recorded SHA256 and clean exit-0
evidence, no unapproved source constructs, no raised limits, no outside-scope
changes, no co-author lines, and no merge conflict. Its corrected-environment
list identifies nine earlier mask modules (round three), which are being
recompiled unchanged in dependency order under the corrected LEAN_PATH.
This is an environment-driven catch-up, not a repeated unchanged full suite.
These modules are not in the new round-eight audit/packing/selector or landed
DigFact_relationInputs import closure; their recompilation therefore does not
invalidate or require repetition of those already-corrected focused compiles.
The import-closure check used P2-SEM-ROUND8-DEPENDENCIES.json.

All nine identified mask modules now pass unchanged against corrected bind
objects, in dependency order (corrected-mask-1-1 through corrected-mask-9-1).
Their exact receipts and source hashes are in COMPILES and selected in FINAL;
their audits use only the standard three axioms. No source theorem was edited.
The final dependency inventory includes this closure: 381/381 refinement
sources match the selected cached source hashes. These nine earlier modules
are additional reused declarations, not new round-eight theorem claims.
The new Lean sources are committed at 57e0cb2288f; FINAL ties their exact
checked hashes to that revision, distinct from their launch parent revision.

The repeated landing review on evidence head 3638bfe6346 exits 0 with every
"without" list empty: 101/101 clean final sources and 101/101 corrected-bind-
first compile entries; no exit-0 entry for a committed source contains sorryAx.
No SHA256 is missing from the branch records. The trial merge has no conflicts,
no out-of-scope paths, no unapproved constructs and no raised limits.
P2-SEM-ROUND8-LANDING.json records the exact invocation and result. Failed
attempt diagnostics remain in the historical receipts; they are not selected
as successful evidence. This check does not close the remaining model packing
or semantic endpoint obligations listed above.

Status: target not yet established.

## Lead review of round 8 (zk-11, 16 November 2026)

Accepted as partial progress. Proved: native semantic_packed composition conditional on exactly SemBFact_public_digest_packed (shape at lines 19-31); the point-selector construction and model identities; both schedule-array identities. The result is correctly labelled a source-to-local-tensor refinement, not yet equality to R0P.semanticPackedLane. review_landing.py at 25c16a16760: 101/101 clean and bind-first; no non-add change; no unsound constructs; no raised limits. The exact shape has been passed to P2-SEM-B.
Next: the model window-packing identity, the composition consumer, terminal_parts, the carried fields, EquationEndpoint and hsem.
Status: target not yet established.
