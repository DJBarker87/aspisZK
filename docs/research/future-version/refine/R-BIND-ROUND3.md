# R-BIND round 3

Internal refinement record. **Status: target not yet established.**

The PIN2 first layer, all five named encoding equalities, both corrected model
bounds, all 14 R33 correspondence theorems, and gates 1 and 2 compile. The
coherent independent model replay validates **547 of the original 550 affected
modules**; three false decode-helper modules remain stopped. The ledger has
562 validated entries including the additional ports and audit modules. A further false decode-only helper statement has been
isolated and proved false; it is not silently weakened. The five named
serializer equalities and PIN2/R33 top statement texts have not been edited.
This is **identical statement TEXT, corrected THEOREM**, wherever the corrected
carrier and experiment have been re-elaborated.

"statement text identical; carrier R0P.Public extended by three fields; the experiment's public parse now accepts exactly the deployed layout; the theorem is the corrected one, not the old one"

## First-layer port and definition corrections

All 14 `.lean` files in PIN2's `first-layer/` compile byte-for-byte under
4.36.0-rc2. The original [PROVENANCE.tsv](r-bind/first-layer/PROVENANCE.tsv),
[revision/path/SHA256 inventory](r-bind/first-layer-provenance.json), and
[per-file empty diffs](r-bind/round3-first-layer.diff.txt) pin this statement.
No proof or statement patch was needed in these 14 modules. This includes the
corrected raw carrier/map, ten R0P extensions, R1TraceValueDecode, and
PublicPrimitiveDecoderWork.

PublicPrimitiveDecoderWork's absent work-instrumentation dependency required
four additional small modules: BinLeafLengthWork, BinLeafBoundedLength,
BinLeafListWork, FixedWidthDecoderWork. They compile byte-identically from the
research sources; [support provenance](r-bind/round3-support-provenance.json).
They are model cost theorems, not measured or emitted execution costs.

First-layer has no PublicRawCore, PublicRawCoreAgreement or R1SpendDataMap.
The [definition correction ledger](r-bind/round3-definition-corrections.json)
and [exact diffs](r-bind/round3-definition-corrections.diff) record the minimum
correction: add pool/domain/destination to the pure raw Common, serialize the
tail after the next frontier, copy the tail in both raw-core adapters, and
retain the bytes unchanged in scalar Public maps. PublicRawCore has compiled;
the adapter and all five named encoding equalities have compiled. Existing whole-record
map identity/composition statements retain their text; constructor proof
patterns name the three new fields. The added mapPublic_binding theorem
explicitly states that all three byte fields are unchanged by every scalar map.

The true encoding-success prefix of the old R1PublicSourceRawSuccess was
extracted, with its eight theorem declarations and proofs unchanged, into
[R1PublicSourceRawEncodingSuccess.lean](../lean/refine/bind/R1PublicSourceRawEncodingSuccess.lean).
[Statement identity](r-bind/round3-encoding-prefix-identity.json) records every
name; it excludes the false decode-only theorem. The original namespace and
full statement of toWire_of_serialize are retained. PublicRawCoreAgreement
imports this encoding-only module. All five named equalities compile:
afterBytes_rawCommon, serialize_rawPublic, serialize_of_toWire,
toWire_of_serialize, mapped_of_core_success. These are local handwritten-model
encoding facts, not emitted/source refinements. Their full text/file:line identities are in the
[five-equality ledger](r-bind/round3-five-equalities.json). Their exact hypotheses
remain in the [statement index](r-bind/round3-theorem-statements.json) and [full elaborated audit output](r-bind/host/round3-public-audit.log).
When the old decoder module is repaired, it must import this prefix rather
than duplicate its declarations.

The further statement-preserving proof repair is
[canonical_map_iff's bindingLengths unfolding](r-bind/round3-proof-only.diff).
The pure-core after_canonical proof splits the destination option to equate
the two literal tag encodings. Neither adds a hypothesis.

The mathematical AspisLib_Guard/QueryAccounting/Recorded/SourceInputs modules
had unused imports of PublicRawAmountGuardAgreement and R1PublicSourceBoundary.
Those eight import lines were removed, with no declaration/definition change;
[exact import-only diff](r-bind/round3-unused-imports.diff). This separates the
corrected mathematical tops from the false, unused source-decoding helpers.
It does not discharge or hide their obligations. The final source-import graph
therefore blocks three helper modules rather than their former 190-module
transitive import closure. The [original import table](r-bind/host/impact.tsv) and
[final registered graph](r-bind/host/round3-registered-graph.tsv) retain both states.

## False helper: exact obstruction and caller obligation

The old `AspisR1.PublicSourceRawSuccess.decode_of_serialize` statement is:

```lean
theorem decode_of_serialize (p : Public) (bytes : Bytes)
    (h : serialize p = some bytes) (hn : NonzeroWithdrawal p) :
    ∃ wire, toWire p = some wire ∧
      PublicByteCodec.decode bytes = some (SemanticPublicWire.toPublic wire)
```

PIN2's corrected `PublicSourceRawMap.decode_of_serialize` additionally requires
`DestinationShape p`. The old helper is false on the corrected raw model's own
domain. [BindRawDecodeCounterexample.lean](../lean/refine/bind/BindRawDecodeCounterexample.lean)
constructs a transfer with zero field coordinates, 32 zero pool/domain bytes,
and `some` 32 zero destination bytes. The following compile with no hypotheses:

- `serialize_success`: the raw serializer succeeds on the exact wire encoding;
- `nonzero`: NonzeroWithdrawal holds (it is True for a transfer);
- `decode_rejects`: the corrected checked decoder returns none;
- `no_decoded_wire`: the old helper's existential conclusion is false.

This is a compiled model-domain counterexample, not a failed tactic promoted
to a mathematical obstruction. No extra guard was inserted into serialization;
Rust's serializer carries this tail, while the public constructors establish
its variant/destination shape. No premise was hidden inside Canonical,
NonzeroWithdrawal, a structure, or an external contract.

The proposed correction, **not applied pending lead direction**, is the exact
old helper statement with `(hd : DestinationShape p)` after `hn`, propagated
through the decode-only source-boundary/amount-guard helpers. Every caller must
establish transfer destination none / withdrawal destination some from the
actual constructors. The encoding-only five named equalities require no such
premise. The R33 top text has been preserved. The exact proposed before/after
statements of all five affected decode-only helpers are in
[the proposal ledger](r-bind/round3-decode-helper-proposal.json); no proposal
was applied. The three stopped modules are R1PublicSourceRawSuccess,
R1PublicSourceBoundary, and PublicRawAmountGuardAgreement. This is a false
auxiliary model statement, not a counterexample to emitted Rust behaviour.
The actual constructor-shaped positive domain is covered by PIN2's explicit
DestinationShape theorem; caller refinement must prove that shape.

## Corrected mathematical tops and constant walk

Both `failure_bound40P_model` and `failure_le_per_query_model` compiled against
the corrected dependency overlay. Their D, P, Q, universal query bound
`hq : ∀ H, (eval H P).1.length ≤ Q`, per-query `Q ≤ 2^150`, failure expression,
and every numerical constant/RHS retain their exact source text. D remains an
abstract model decoder, P a model prover, and hq/hQ the original query-budget
preconditions. This lane neither instantiates D with Rust nor discharges hq
for an arbitrary physical adversary. No new destination, external-contract,
platform-width, cryptographic, or payout premise was added to these tops.

All 14 R33-NV correspondence declarations compiled, including effectiveProof_eq,
execution_agreement, verifier_effective, claims_canonical, derived_canonical,
finalPart_iff, verify_iff, typed_row33, decision_eq, run_effective,
run_agreement, old_accepts_new, new_accepts_old, prover_accepted_iff. Their
shape/acceptance/canonical-family hypotheses are retained exactly where the
full statements display them. In particular prover_accepted_iff is equality
of accepted sets of oracle worlds after H-dependent pointwise postprocessing;
it does not construct a new oracle Program or prove a query reduction.

[Full source statements with file:line](r-bind/round3-top-statements.json),
[bound source](../lean/refine/bind/AspisR33FailureBoundModel.lean),
[correspondence source](../lean/refine/bind/AspisR33Correspondence.lean), and
[full elaborated types/axioms](r-bind/host/round3-top-audit.log) pin the exact
claims and every hypothesis. These are corrected **model theorems**, not
source-to-model refinements or a deployed-security result.

The final audit prints the two bounds and all 14 correspondence theorem axioms
(and final_decoding40/hq_of_done). All 18 outputs use only propext,
Classical.choice, Quot.sound; there are no emitted external axioms to map.
The checked-kernel constant walk follows types, definitions, **theorem/opaque
bodies** (`value? true`), and inductive constructors: **53,157 constants**,
with exactly those same three axiom names. It confirms parsePublic,
decodeAfter, readDestination, canonical, and all three binding projections of
both R0P.Public and SemanticPublicWire.Common. The actual parser/canonical
bodies are printed. It also checks that none of the three stopped helper
modules occurs in the imported environment. The earlier 5,139-node
[definitions/type-only preflight](r-bind/host/round3-top-audit-definitions-preflight.log)
is explicitly superseded as the proof-footprint walk; its omission of theorem
bodies was corrected before the final result.

The final [port/helper audit](r-bind/host/round3-public-audit.log) gives full
elaborated types and axioms for 242 public declarations. The
[source index](r-bind/round3-theorem-statements.json) records 255 declarations
including private helpers. Generic field/typeclass, basis, parser-success and
canonicality premises remain those displayed by the source/elaborated types;
porting does not discharge any of them for emitted code. The broader
[closure declaration dump](r-bind/host/round3-closure-statements.log) contains
8,324 theorem types, including generated/auxiliary declarations. That is an
inspection inventory, not 8,324 new security claims.

## Gates 1 and 2

[BindRecordedGates.lean](../lean/refine/bind/BindRecordedGates.lean) proves
`parsePublic recordedPublicBytes = some expectedPublic` for **both** the
recorded transfer and withdrawal, plus explicit pool, deployment-domain and
destination equations. These are closed finite model facts with no theorem
hypotheses. They do not prove emitted execution, general adversarial
refinement, cryptographic soundness, settlement authority, or a probability
bound.

The byte lists are assembled from literal independently extracted blocks,
not defined by a model encoder. [Extraction provenance](r-bind/extracted-fixtures.json)
retains all six input blobs/SHA256s, finalized settlement signatures/slots,
checkpoint and account hashes, offsets and decoded values. Extraction was
re-run and verified against the immutable blob pins. The separate
[literal identity check](r-bind/check-gate-bytes.py) verifies the Lean byte
blocks concatenate to exactly the two extracted blobs:

| Recorded run | Bytes | SHA256 |
| --- | ---: | --- |
| transfer, slot 521356085 | 1520 | `56d20e1952fc1a35176502105d32c0ea55b4797fdc403d8b754225ffbc35338f` |
| withdrawal, slot 521357198 | 1524 | `736de5e17b240e6289905bfb450a70a109bbcb52aa35686ed4daf7d1ae983008` |

Named 32-byte block equalities and symbolic frontier/round-trip lemmas compose
the proof; the full parser is not kernel-normalized on a 1524-byte literal.
The scalar nonzero decision added is the small fact
`(250 : ZMod 2147483647) ≠ 0`. The permanent
[gate generator](r-bind/generate-fixture-gates.py) and
[teeth generator](r-bind/generate-fixture-teeth.py) both pass `--check` with
exact generated-source identity; the symbolic frontier/prefix strategy is
part of their output. [Mutation bytes/offsets/hashes](r-bind/gate-mutations.json)
record the six concrete instances of the four required teeth classes.

[BindRecordedTeeth.lean](../lean/refine/bind/BindRecordedTeeth.lean) compiles
append-one-byte and flag-2 rejection for each of these same fixture prefixes,
withdrawal with flag 0 and no destination, and transfer with flag 1 and the
recorded withdrawal destination. The full flag-2 theorem composes cursor prefix
lemmas with the named PIN2 `bad_destination_tag`; it is not merely a theorem
about readDestination. The other proofs use PIN2's named trailing/shape teeth.
All accepted/teeth `#print axioms` outputs use only propext, Classical.choice,
Quot.sound. Gate 3, the emitted serializer/model equation, remains open; none
is assumed by these proofs.

The fixtures were produced by the 12-Nov freeze deployment (`3d700effcab`),
not the 16-Nov pinned artifact. [Freeze-to-pin function-span identity](r-bind/freeze-pin-serializer-check.json)
and its [empty diff](r-bind/freeze-pin-serializer.diff) were rechecked:
`public_bytes`, both nested helpers, `semantic`, `private_public`, and
`withdrawal_public` are text-identical at `3d700effcab` and `3df10bfced17`.
This is text/layout identity, not an emitted byte equation or artifact identity.

## Carrier/parser before and after; security interpretation

The [complete before/after source blocks](r-bind/round3-definition-deltas.json)
cover Public, decodeAfter, and both relevant SelChecks.publicParsed fields.
Before, Public ended at nextFrontier. After, it additionally carries:

```lean
pool : List (Fin 256)
deploymentDomain : List (Fin 256)
destination : Option (List (Fin 256))
```

Before, decodeAfter read index, snapshot frontier, next root, next frontier,
and immediately required EOF. After, it reads those same coordinates, then
32-byte pool, 32-byte domain, a 0/1-tagged optional 32-byte destination, and
requires EOF. PublicOptionShape enforces destination none for transfers and
some for withdrawals. The SelChecks source field remains exactly:

```lean
decoded : R0P.Public SemanticPublicWire.M31
publicParsed : SemanticPublicWire.parsePublic pub.pubBytes = some decoded
```

Its meaning changes because both decoded and the parser refer to the corrected
model. The source text identity is not identity of the old theorem/event.

The corrected model tops have replayed on the corrected carrier: statement text identical; carrier R0P.Public extended by three fields; the experiment's public parse now accepts exactly the deployed layout; the theorem is the corrected one, not the old one. Source-to-model joins and the deployed security target remain open.


### Exact definition blocks for requirement (a)

Public, before:

```lean
structure Public (K : Type) where
  variant : Variant
  anchor : Digest K
  nullifier : Digest K
  assetId : K
  recipient : Option (Digest K)
  change : Digest K
  withdrawalAmount : Option K
  nextPairIndex : Nat
  snapshotFrontier : Fin 20 → Digest K
  nextRoot : Digest K
  nextFrontier : Fin 20 → Digest K
```

Public, after:

```lean
structure Public (K : Type) where
  variant : Variant
  anchor : Digest K
  nullifier : Digest K
  assetId : K
  recipient : Option (Digest K)
  change : Digest K
  withdrawalAmount : Option K
  nextPairIndex : Nat
  snapshotFrontier : Fin 20 → Digest K
  nextRoot : Digest K
  nextFrontier : Fin 20 → Digest K
  /-- PIN2 binding suffix of `public_bytes`: `statement.pool` (32 bytes). -/
  pool : List (Fin 256)
  /-- PIN2 binding suffix: the deployment domain (32 bytes). -/
  deploymentDomain : List (Fin 256)
  /-- PIN2 binding suffix: the withdrawal destination token account (32 bytes),
  present exactly for a withdrawal (`has_destination = 1`). -/
  destination : Option (List (Fin 256))
```

decodeAfter, before:

```lean
def decodeAfter (anchor nullifier : Digest) (assetId : M31) (change : Digest)
    (bytes : List Byte) : Option Common := do
  let (index, rest) ← readIndex bytes
  let (snapshot, rest) ← readFrontier rest
  let (root, rest) ← readDigest rest
  let (frontier, rest) ← readFrontier rest
  if rest.isEmpty then
    some ⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier⟩
  else none
```

decodeAfter, after:

```lean
def decodeAfter (anchor nullifier : Digest) (assetId : M31) (change : Digest)
    (bytes : List Byte) : Option Common := do
  let (index, rest) ← readIndex bytes
  let (snapshot, rest) ← readFrontier rest
  let (root, rest) ← readDigest rest
  let (frontier, rest) ← readFrontier rest
  let (pool, rest) ← readBytes32 rest
  let (domain, rest) ← readBytes32 rest
  let (destination, rest) ← readDestination rest
  if rest.isEmpty then
    some ⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩
  else none
```

For both AspisOneTx and AspisR33 SelChecks, before and after source text is
the same `decoded` / `publicParsed` block printed above. Before it used the
old Public and EOF-before-tail parser; after it uses the extended Public
and full-tail parser. The complete record also retains the semantic field
in both [before/after entries](r-bind/round3-definition-deltas.json).

## Rebuild, audits, receipts and remaining work

The serial success-ledger driver references shared dependencies, checks every
affected predecessor, checks HOLD before each wrapper launch, and uses one
`FV_CAP_G=8 fv_slot.sh` scope at a time with `lean -j1 -M7000
-DElab.async=false`, MemorySwapMax=0. Admission refusal exit 75 now waits
180 seconds and retries up to ten times with fresh attempt names. No refusal
has been treated as a Lean failure. Unaffected R0P objects are symlink
references because Lean resolves a namespace at the first matching directory;
no object tree was copied and no symlink may satisfy an affected ledger edge.

The original 550-module Core-affected closure gains PublicRawCore and
PublicRawAmountGuard when the pure raw carrier changes. Support/gate/audit
modules are separately registered. The final
[ledger integrity audit](r-bind/host/round3-ledger-audit.json) reports 562 valid
entries / 565 registered and zero errors: each source hash matches, each
corrected object is present and is not a symlink, every affected predecessor
is successful, and no predecessor was rebuilt after its consumer. The
[success ledger](r-bind/host/round3-ledger.tsv) and
[build summary](r-bind/round3-build-summary.json) distinguish:

- 547/550 original affected modules validated; precisely the three named false
  helper modules are stopped;
- 15 additional validated modules, including PIN2_PublicWireTeeth, raw-core,
  work, encoding-prefix, fixture and inspection modules;
- 14 round-one successes reused with matching hashes (13 inside the original
  affected set, plus PIN2_PublicWireTeeth); all other valid entries compiled
  in round 3;
- 559 physical round-3 compiles: 550 successes and nine unsuccessful attempts,
  including the one deliberate own-job termination. Audit replays had a
  changed audit source/new evidence requirement, not an unchanged regression.

[All 578 compile receipts across rounds](r-bind/host/round3-compile-receipts.json)
retain exact target, inner and capped wrapper commands, LEAN_PATH, source
SHA256, exit, wall, peak RSS, cgroup peak/limits, swap, admission and axiom
output. The 19 pre-round-three rows are labelled by their original attempts;
they are not new validation. A target with no #print command has explicit
axioms=N/A, rather than a claim of an axiom-free theorem. Source identity is
pinned by [SHA256/Git blob manifest](r-bind/round3-source-manifest.json) and lane
parent `7814353fc70f89883fcfb6a8a260397d490e1871` (including round-two
`01d63534478` and lead rulings). Shared X6/P0 sources remain identified by
source hash and their recorded baseline source paths.

Measured round-3 compile wall sums are 3,327.21 seconds (all attempts),
3,204.33 seconds (successful attempts), excluding slot/admission waiting and
compile-free work. Peak RSS is 6,278,652 KiB, at BinHonestStartFrames
(27.16 seconds, exit 0); all round-3 swaps are zero. Peak charged cgroup memory
is separately recorded, not substituted for RSS. No memory-pressure kill,
cap increase, frozen-manifest replay, package-wide build, Aeneas replay, Rust
or SBF rebuild ran. Final lane footprint: 169 MB, below 3 GB. No lane compile
is left running. The [environment check](r-bind/host/round3-env-check.log) passed all four emission pins; no field
abstraction module was imported or needed by this model-only replay.

The [key target table](r-bind/round3-key-compiles.md) extracts the five-equality,
fixture, top and final-audit successes from that packet.

Initial failures are retained: namespace object lookup, missing two support
module imports, fixture frontier defeq recursion depth, and the undischarged
nonzero scalar. One own fixture job was terminated at 61.52 seconds / 3,515,496
KiB RSS after identifying avoidable frontier normalization; the replacement
uses symbolic list/block lemmas and passed. No memory-pressure kill or cap
increase occurred. The bindingLengths unfolding, destination-match split,
and closure-dump Nat annotation failures are retained too. Failed elaborations
can print compiler-generated sorryAx in their logs; these are failed receipts,
never installed as corrected predecessor objects or accepted axiom evidence.
No committed Lean source contains an axiom, sorry/admit, native_decide or
ofReduceBool. No Rust, emission or Aeneas/library source was edited.

The remaining local blocker is the three decode-helper modules and their
five statements, with the compiled counterexample and concrete correction
proposal above. A lane STOP marker prevents an accidental full-helper retry;
`--safe` covers the independent mathematical closure. The next deliverable is
lead direction on that explicit DestinationShape propagation, proof of the
actual constructor/caller shape, and repair/replay of those three modules.
The old decoder module must re-export the encoding prefix rather than duplicate
its names. The later emitted serializer/model join (gate 3) and the payout
obligations remain open; no old cached object supplies them. Source/fidelity,
query game and release target have not been weakened.

Status: target not yet established.

## Lead review of round 3 and ruling on DestinationShape (zk-11, 16 November 2026)

Accepted:
- the first-layer port;
- 547 of 550 affected modules validated, with the ledger;
- the 14 R33 theorems on the corrected carrier;
- the constant walk (53,157 constants), standard axioms;
- gates 1-2 on the recorded withdrawal and transfer, and the teeth.
Ruling: the proposed correction is AUTHORISED. Add `(hd : DestinationShape p)` to the five decode-only helpers exactly as in r-bind/round3-decode-helper-proposal.json. This is PIN2's own corrected form (PublicSourceRawMap.decode_of_serialize requires DestinationShape), and the old helper is false on the corrected model's domain (BindRawDecodeCounterexample.lean).
Condition: DestinationShape must be discharged by every caller inside the R33 closure, from the actual constructors (transfer: destination none; withdrawal: destination some), using PIN2's DestinationShape theorem. No new hypothesis may reach failure_bound40P_model, failure_le_per_query_model or the R33-NV theorems. If a caller cannot discharge it, stop and report that caller.
Status: target not yet established.
