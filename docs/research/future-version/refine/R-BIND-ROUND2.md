# R-BIND round 2: proof-only rebuild stopped on raw serializer mismatch

16 November 2026. Branch `aspis/r-bind-20261116`, starting revision
`a5060d3b142` (round-one port `079a8965150` plus lead review).
Read `/Users/dominic/ZK/AGENTS.md` completely and the binding lead review.
**The 550-module rebuild and the corrected top closure are not established.**
No PIN2 or R33 source statement, Rust source, emitted Lean, Aeneas library,
or shared object was edited. No key was created, removed, or modified.

## Stop condition: the raw serializer theorem is false with unchanged definitions

Source inspection found an affected predecessor that cannot be repaired by a
proof-only patch. This is a handwritten model mismatch, not a counterexample
to the pinned Rust serializer or to the corrected PIN2 codec.

`R1PublicSourceRaw.lean` defines its `Common` without pool, deployment domain,
or destination. `rawCommon` drops those coordinates from the corrected
`SemanticPublicWire.Common`. Its `afterBytes` at lines 130–134 still stops
after the next frontier. Its `serialize` at lines 139–151 consequently emits
the pre-PIN2 lengths, 1455 transfer / 1427 withdrawal. `mapCommon` at line 60
also visibly omits the corrected Common's three mandatory fields; no attempt
was made to fill these with arbitrary defaults.

The exact existing source statement at `R1PublicSourceRawMap.lean:102` is:

```lean
theorem afterBytes_rawCommon (c : SemanticPublicWire.Common) :
    afterBytes (rawCommon c) = some (SemanticPublicWire.afterBytes c)
```

Here unqualified `afterBytes` and `rawCommon` are in
`AspisR1.PublicSourceRaw`, and `SemanticPublicWire` is
`AspisR1.SemanticPublicWire`. There are no hypotheses restricting `c`.
This is a local model-to-model serializer theorem, not emitted-code refinement.
The [unchanged source excerpt](r-bind/host/raw-map-obstruction-source.txt)
retains the statement and its context. Host source hashes:

| Module | SHA256 |
| --- | --- |
| R1PublicSourceRaw | `9bf12688b5f57a6ea25011e56ee34c15e3f977d7c9f3f4a06aa32a7a75f7a84e` |
| R1PublicSourceRawMap | `2af1c1d0d5f6518ffe639947a5c4fa0e4e42b42eb20fc02c04ed806f5eddee51` |

The contradiction is symbolic, with no large recurrence or concrete reduction:

- The raw successful after-state value has length `8 + 640 + 32 + 640 = 1320`.
  `rawField` always supplies canonical limbs, so applying the raw functions
  to `rawCommon c` does not cause field rejection.
- The corrected value appends `bindingBytes c`. Its pool and domain are
  length-32 subtypes. Destination encoding has length 1 for `none`, or 33 for
  `some d`. Hence corrected after-state length is 1385 or 1417, never 1320.
- For an explicit model-domain counterexample, take every field coordinate and
  the index to be zero, both binding byte arrays to be 32 zero bytes, and
  destination `none`. The old side is `some` of 1320 zero bytes and the corrected
  side is `some` of 1385 zero bytes. This also has the transfer's valid option
  shape when placed in a transfer Wire with a zero recipient.

This is an **analytic source-level counterexample**, not a newly compiled Lean
counterexample theorem. No old dependent object was loaded against the new
carrier to manufacture a formal result.

Exact before/after type boundary, if the old raw definitions were kept: the
existing statement above would have to be replaced by the following prefix
statement (shown for review, **not implemented or accepted**):

```lean
theorem afterBytes_rawCommon (c : SemanticPublicWire.Common) :
    afterBytes (rawCommon c) = some
      (PublicIndexListCodec.encode c.nextPairIndex ++
       PublicFieldBlockCodec.encodeFrontier c.snapshotFrontier ++
       PublicFieldBlockCodec.encodeDigest c.nextRoot ++
       PublicFieldBlockCodec.encodeFrontier c.nextFrontier)
```

That would discard the binding-tail conclusion and does not meet this lane's
target. The downstream unchanged statements `serialize_rawPublic` (:111),
`serialize_of_toWire` (:116), `toWire_of_serialize` in
`R1PublicSourceRawSuccess`, and `mapped_of_core_success` in
`PublicRawCoreAgreement` likewise cannot equate old full bytes with corrected
full bytes. A proof tactic change cannot supply the missing 65/97 bytes.

Recommended next scope: preserve the original equality and all PIN2/R33 top
statements, but explicitly authorize correction of the handwritten raw carrier,
maps, serializer, and `PublicRawCore` adapters to carry and serialize the binding
tail. This is a model-definition change beyond the present **proof-only** scope;
it is not a proposal to weaken a theorem or reshape the corrected model.

The obstruction is in both requested roots' affected import closure:

```text
AspisR33FailureBoundModel -> AspisR33FailureBoundJoined -> AspisR33CleanJoin
 -> AspisR33FailureBound -> AspisLib_Recorded -> R1PublicSourceBoundary
 -> R1PublicSourceRawSuccess -> R1PublicSourceRawMap
AspisR33Correspondence -> AspisRec40Decision -> AspisRec40ChargePrefix
 -> AspisLib_QueryAccounting -> R1PublicSourceBoundary
 -> R1PublicSourceRawSuccess -> R1PublicSourceRawMap
```

## Rebuild setup, reused successes, and cancellation

The host environment check passed all four pinned emission SHA256 values.
HOLD was absent at admission request and subsequent checks. Shared dependencies
were referenced through the recorded verifier LEAN_PATH, with bind objects
first; no object tree was copied. Field-abstraction modules were not needed.

[rebuild.py](r-bind/rebuild.py) stages all 550 source modules under
`W/p0/bind/src`, sorts the affected graph topologically, verifies each affected
predecessor's success-ledger source hash and object before its consumer, uses
one serial `FV_CAP_G=8 fv_slot.sh` request, and compiles with
`lean -j1 -M7000 -DElab.async=false`. It stops on the first unsuccessful target,
uses fresh attempt names and temporary output followed by rename, and retains
replaced objects in quarantine. Unaffected dependencies remain referenced.
Its 600-second per-module timeout provides the no-progress review boundary
once admitted. A lane STOP marker now prevents resumption without resolving
the raw serializer scope issue.

`W/p0/bind/ledger.tsv` exists; [local snapshot](r-bind/host/ledger.tsv).
It contains **13 reused round-one affected-module successes**, each with source
SHA256, original attempt, exit, measured wall and peak RSS. Source hashes and
object presence matched. Their full commands, swap=0, limits and axiom evidence
remain in the existing [compile receipts](r-bind/host/compile-receipts.json).
The fourteenth port module, PIN2_PublicWireTeeth, is outside the 550-module
baseline closure and retains its separate round-one receipt. No previously
successful compile was rerun unchanged.

First queued target: `R0P.Asset`, attempt
`R-BIND2-R0P_Asset-1794815449860579233`, through the capped wrapper. Driver PID
3015924 and slot-waiter PID 3015925 were started by this lane. The wrapper never
acquired a slot: its receipt directory remained empty (no argv, limits, time,
exit, or scope receipt). On discovering the semantic obstruction, both own
processes were stopped, and a subsequent process check confirmed both absent.
No other process or service was signalled. **This was cancellation before
admission, not a Lean compile, failed proof, timeout, or memory kill.** Compile
exit/wall/RSS/swap/axioms for this queued request are N/A. No new corrected
dependent-module success is claimed. Lane footprint at stop: 12 MB, below 3 GB.

There are zero proof patches and zero statement edits to diff. The remaining
537 affected modules have not compiled over the corrected carrier. Task 2's two
top bounds and 14 R33-NV theorems, their corrected constant walk and closure audit
are **pending**. No new axioms audit or full manifest replay ran.

## Compile-free acceptance-gate preparation

These checks were prepared while the first target waited for a host slot.
They are not substitutes for gates 1 or 2, and were not promoted to compiled
accepted-run theorems after the stop condition.

[extract-fixtures.py](r-bind/extract-fixtures.py) reads the six immutable Git
blobs from the round-one candidate inventory, checks every SHA256, and extracts
the exact two settled requests and recorded account snapshots. It independently
assembles bytes in pinned Rust field order; it does not call a model Wire
encoder. It checks:

- recorded instructions equal the proof plan's request bytes;
- settlement signatures match and outcomes are finalized with no error;
- request pool/domain equal the expected pool and 32 repetitions of byte 05;
- checkpoint pool/domain/sequence/global anchor match the request;
- the selected lane's pre-state tree supplies the index and full frontier;
- the recorded proof account's first 688 bytes are the typed ASJA afterstate;
- its incremented index, root, and full frontier match the finalized post-lane
  tree exactly; all serialized field limbs are canonical;
- withdrawal destination is the specified `DS6q8m2HspbTzagTA4KMbzsQMBpU13Aarjf2WYLpgVM9`;
  transfer destination is absent.

The extraction [record](r-bind/extracted-fixtures.json) retains all input Git
blobs/hashes, account keys and account-data hashes, extraction offsets, decoded
coordinates, transaction signatures/slots, and output bytes/hashes.
The snapshots' pre commitment is processed; the matching post commitment is
finalized. This is an offline historical-fixture check, not a new RPC claim.

| Fixture | Length | Independently extracted public-byte SHA256 |
| --- | ---: | --- |
| transfer, slot 521356085 | 1520 | `56d20e1952fc1a35176502105d32c0ea55b4797fdc403d8b754225ffbc35338f` |
| withdrawal, slot 521357198 | 1524 | `736de5e17b240e6289905bfb450a70a109bbcb52aa35686ed4daf7d1ae983008` |

The byte lists are retained separately for [transfer](r-bind/transfer-public-bytes.json)
and [withdrawal](r-bind/withdrawal-public-bytes.json). Gate 1's compiled
`parsePublic recordedPublicBytes = some expectedPublic`, binding-field equations
and axioms are still **pending**. Gate 2's four concrete full-parser mutation
theorems are also **pending**; the round-one generic teeth are reused only as
available lemmas, not as evidence for uncompiled concrete applications.

## Freeze versus pin serializer check

This text-check portion is complete. [check-freeze-pin.py](r-bind/check-freeze-pin.py)
compares complete function spans at `3d700effcab` and `3df10bfced17` in
`crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs`.
`Public::public_bytes`, both nested helpers (`fields`, `frontier`),
`Public::semantic`, `private_public`, and `withdrawal_public` are text-identical.
The [function hashes and line locations](r-bind/freeze-pin-serializer-check.json)
are retained, and the [function-span diff](r-bind/freeze-pin-serializer.diff) is
empty. Other functions in the file differ; this result is deliberately scoped
to the serializer and its repository callees. Rust builtin/library operations
are not claimed to have an emitted-code proof by this comparison.

The fixtures came from the 12-Nov freeze deployment. Serializer text identity
does not equate the two deployments' complete artifacts or establish a full
emitted byte equation.

## Gate 3 and final validation boundary

Checked the available P2-SEM branch through
`656544943d71336c5bf801591b7482859318c003`, later than the brief's `974a0882977`.
It adds emitted frontier bytes and existing R1 field-block codec agreements;
its record still distinguishes these helpers from a full public serializer
and parser join. A full equation has not landed in that inspected source set.
**Gate 3 remains pending.** No helper contract or full-equation hypothesis was
assumed by this lane.

New validation actually run: environment/emission hash check; source/ledger
checks; independent fixture extraction with account-state joins; serializer
function-span diff; Python syntax checks for the new harnesses. All passed
after correcting extraction-harness JSON nesting and the ASJA version-byte
expectation; these were harness errors, not fixture failures. No Lean release
result was produced in round two, so there is no new `#print axioms` output.
The round-one 106-public-theorem audit remains reused evidence only, with its
standard three axioms; it is not an audit of a corrected R33 closure.

Next deliverable: a lead ruling authorizing the necessary raw model-definition
correction while retaining the full-byte equalities and PIN2/R33 statements,
then the focused corrected raw modules, staged dependency rebuild, compiled
fixture gates, constant walk and one coherent closure/axioms audit. No full
manifest replay without lead approval.

Status: target not yet established.

## Lead ruling on the round-2 stop (zk-11, 16 November 2026)

The stop is correct, and the prefix-statement alternative is refused because it would discard the binding-tail conclusion. Correction of the hand-written raw carrier, its maps, its serializer and the PublicRawCore adapters is AUTHORISED as part of the R-BIND model correction, with every theorem statement preserved: afterBytes_rawCommon, serialize_rawPublic, serialize_of_toWire, toWire_of_serialize, mapped_of_core_success, and all PIN2/R33 tops.
PIN2 already made this correction. research docs/research/100bit-spend-path-20261013/evidence/pin2-public-binding-20261110/first-layer/ contains corrected R1PublicSourceRaw.lean and R1PublicSourceRawMap.lean, R0P extensions (Asset, CoreExt, Value and others), R1TraceValueDecode, PublicPrimitiveDecoderWork, and a PROVENANCE.tsv. Port that first layer, as round 1 ported sources/. Write new definitions only where first-layer has none, and record each with its reason.
Status: target not yet established.
