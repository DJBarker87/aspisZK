# P2-SEM round 1

Pin/environment and dependency tree: [P2-SEM-INVENTORY.md](P2-SEM-INVENTORY.md).
No Rust, pinned emission or model source was changed. No wallet keys were created.

## Symbolic Poseidon projection

Source: [AspisSemanticProjection.lean](../lean/refine/AspisSemanticProjection.lean).
Full theorem statements are the declarations `AspisRefine.Semantic.pack_three_residuals`
(line 13) and `AspisRefine.Semantic.poseidon_projection` (line 27).
The former states that `R0P.pack4 B` of four arbitrary three-branch weighted
successor differences equals the same weighted differences of the four packed
inputs. The latter instantiates that identity with the **existing**
`R0P.poseidonScalarResidual` definition, arbitrary `Openings K`, block factor,
local selector vector and group `Fin 4`. Leading/full/internal round definitions
stay symbolic. The quantifiers are over any field K, subfield F and existing
PackBasis F, with no extra proof hypotheses.

Classification: model algebra theorem. It discharges the algebraic distribution
step in oracle projection; it does **not** establish the emitted
`evaluate_state_only_poseidon_oracle_projected` function, raw-limb rounds,
prepared products, array map/from_fn, selector construction or any acceptance
join. No table, recurrence or concrete kernel was reduced. PackBasis independence
is an existing model parameter and is unused in these proofs; no premise contains
the desired equality.

Compile `P2-SEM-projection-1`: exit 0, wall 5.01 s, peak RSS 3,411,540 KiB,
swaps 0; cgroup MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0.
Both `#print axioms` outputs contain exactly propext, Classical.choice,
Quot.sound. No emitted external axiom occurs. Exact command, source hash,
source revision and complete resource/axiom receipts are retained in
[P2-SEM-COMPILES.json](P2-SEM-COMPILES.json). HOLD was absent immediately before
launch. Only this changed module compiled; existing pinned model objects were
reused by reference. No manifest replay was run.

Status: target not yet established.

## Tensor selector row refinement

[AspisSemanticSelectors.lean](../lean/refine/AspisSemanticSelectors.lean) contains
full statements for `selector_shift`, `selector_low`, `selector_row_refines`
and `selector_row_outside`. These are respectively the width-generic shift
identity, low-bit remainder identity, source-to-model selector row equality,
and exact out-of-model-domain abort. `absSelectors` maps both high/low arrays
pointwise with absQM31. `selector_row_refines` quantifies over an arbitrary
emitted selector and Usize row and proves existence of a canonical result z,
the exact emitted `.ok z` result, and
`absQM31 z = R0P.copySelectorRow (absSelectors s) ⟨row.val, hr⟩`.

Hypotheses: row.val < 1024 is precisely the model's Fin 1024 domain;
all 64 high and 16 low entries canonical is the field lane's arithmetic
precondition (plan Canon/O-CANON). Callers must prove both. The complementary
row.val >= 1024 case aborts with `.arrayOutOfBounds` for every selector,
without canonicality hypotheses. Thus the whole emitted row domain is
accounted for. S1 verifier:17851 is discharged: 4 is below either supported
word width 32 or 64. No PlatformWord64, table property, field equality,
other-lane fact or external contract is assumed. The multiplication theorem
is the already proved `qm31_mul_refines`, reused unchanged.

This closes the tensor **row selector helper**, not finish_selector_tensor_basis,
accumulate_endpoint_selector_tensor_basis, windowed patterns, the whole copy
kernel, semantic_packed or item 7 as a whole.

Focused compile history is fully retained in P2-SEM-COMPILES.json. Attempts 1–3
failed on tactic/library interface details (broad simp loop, shift notation,
array getElem exposure); no memory failure or mathematical counterexample.
Attempt 4 compiled the model-domain theorem. Attempt 5 added and compiled the
complementary abort case: exit 0, wall 0:05.33, peak RSS 3918988 KiB, swaps 0. All four final theorem audits contain exactly propext,
Classical.choice, Quot.sound. Failed diagnostics mentioning sorryAx are failed
elaborations, not accepted/committed proof holes. Every launch checked HOLD,
used an 8 GiB no-swap scope and compiled only this module. No full replay.

The ABS cache was reused by reference; the 20 shared branch source files
hash-match W/p0/abs/src (P2-SEM-ABS-CACHE.json). No object tree was copied.

## Symbolic public field serializer

[AspisSemanticPublicFields.lean](../lean/refine/AspisSemanticPublicFields.lean)
proves `extend_bytes`, `public_fields_loop_length` and `public_fields_length`.
Their complete statements quantify arbitrary output Vec, arbitrary source
slice/iterator, canonicality of every source field, and the exact capacity
bound `out.length + 4 * remaining_fields <= Usize.max`. The result is an
actual successful emitted serializer return with exact output length. Iterator
exhaustion includes i >= length; the proof recurses on remaining length.
Classification: local source-helper refinement (length/termination); it does
not yet identify the bytes with the model encoding or establish complete
Public.public_bytes serialization. Canonicality and Vec-capacity are explicit
source domain preconditions; neither carries the conclusion. No wrap site
occurs directly in this helper. No opaque external behaviour is used.

Attempt publicfields-7 passed (3.33 s, 3,094,328 KiB RSS, swaps 0); its three
axiom audits contain exactly propext, Classical.choice, Quot.sound. Earlier
focused attempts and the inspect-only diagnostic are retained in the compile
JSON; failures were import/exposure and tactic matching errors, not memory
pressure. No constant array or concrete table was reduced. The output byte
length is proved by induction, and the byte clone uses Aeneas's real library
clone_spec. Same pinned objects, 8 GiB/no-swap cap, one module per launch;
HOLD checked before each launch. No full regression.

## Finding: PIN2 public binding suffix versus strict model codec

Pinned `Public.public_bytes` appends `pool[32]`, `deployment_domain[32]`, a
one-byte destination-option tag, and (for Withdrawal) destination[32]. See
Funs.lean:24360–24380 (transfer), 24931–24954 (withdrawal; locate by final
`p.pool`/`p.deployment_domain` references). The bytes are passed without slicing
to SemanticTranscript.new (Funs.lean:25109–25119). Public.semantic fixes no
destination for Transfer, and some destination for Withdrawal (13953–14024).
The semantic section before that binding suffix has the model's layout.

The existing R1SemanticPublicWire.encode (ported source:50) ends after
nextFrontier. decodeAfter (ported source:68) rejects trailing bytes. The R1
reader uses parsePublic on the WHOLE statement.pubBytes
(R1LiteralSemanticView.lean:46), and AspisR33Checks.lean:33 requires that parse.
No suffix-consuming model layer was found on that path. Model encoded lengths
are 1455 (transfer), 1427 (withdrawal); the source's additional bindings are
65 and 97 bytes respectively. These are distinct from the opening S2 tag 2.

[AspisSemanticPublicFinding.lean](../lean/refine/AspisSemanticPublicFinding.lean)
proves full statements for `public_oversized_rejected`,
`public_binding_suffix_rejected`, `canonical_public_binding_mismatch`, and
`public_binding_mismatch_satisfiable`. These show symbolically that the strict
model parser rejects any bytes longer than 1455, in particular a model wire
encoding followed by any >=65-byte suffix. For canonical wires the unextended
encoding succeeds; an explicit all-zero canonical transfer wire witnesses
nonvacuity. No fields, digests or frontier tables are evaluated. The canonical
option-shape hypothesis is the existing model domain; it does not assume a
parse result. The satisfiability theorem has no hypotheses.

Classification: proved model-domain counterexample to the suffix-preservation
join, plus static pinned-source evidence for the appended suffix. A complete
emitted Public.public_bytes equation has NOT yet been proved, so this record
does not mislabel that as a compiled emitted counterexample or an accepted
validated on-chain fixture. The source-to-model public serialization join is
STOPPED pending lead reconciliation of the actual binding-byte model. Do not
remove the suffix from abs(pub), weaken decodeAfter, or replace the model to
fit a local lemma. Statement validation does not delete those serialized bytes.
This finding does not invalidate the independently proved selector or packing
identities.

publicfinding-2: exit 0, wall 3.63 s, peak RSS 3,416,992 KiB, swaps 0;
all four axiom audits standard. Attempt 1 required an explicit symbolic iota
simplification after the variant case split; retained with its source hash.
No manifest replay. Exact commands and limits are in P2-SEM-COMPILES.json.

## Checked public abstraction and its limits

[AspisSemanticPublic.lean](../lean/refine/AspisSemanticPublic.lean) defines
`publicOfBytes : Bytes -> Option LiteralTranscript.Public`,
`absPublic : emitted Public -> Result (Option LiteralTranscript.Public)`,
and `absStatement` composed with the emitted statement.semantic_public.
It uses the **complete emitted Public.public_bytes**, with no re-encoding or
suffix truncation. Outer Aeneas abort/divergence is preserved. Inner serializer
error or an oversized model frame has no abstraction (none). Returned model
values have the same bytes and tag 2 (the selected one_tx S2 opening tag,
not the transfer/withdrawal byte); the exact defined domain is
`75 + bs.length <= SelectedTranscriptParams.L`.

Full theorem statements: `absStatement_transfer`, `absStatement_withdrawal`
prove the two emitted projection cases with no hypotheses;
`publicOfBytes_domain` proves the iff above;
`publicOfBytes_values` proves identical bytes/tag for every result;
`publicOfBytes_satisfiable` explicitly witnesses the bounded carrier on [].
The last is a frame-carrier satisfiability check only: [] does not parse as a
semantic public statement. It is NOT successful serialization of a validated
emitted statement. Successful source-domain satisfiability and the model's
publicParsed compatibility check remain open, and the suffix finding above
prevents claiming that compatibility from the current strict codec.

publicabs-2 passed, exit 0, wall 3.05 s, RSS 4,158,080 KiB, swaps 0.
All five theorem audits (and both abstraction-definition audits) are within
propext/Classical.choice/Quot.sound; some use a subset. No emitted external
axiom occurs. Attempt 1 only failed on an ambiguous Byte identifier; the
qualified model byte fixed it. Exact hashes, commands and receipts retained.
No source behaviour is taken as a contract hypothesis in these definitions.

## Round-1 handoff

Established: static pinned call-tree/S1/interface inventory; symbolic model
Poseidon projection; emitted tensor row-selector equality to copySelectorRow
on Fin 1024 and exact abort elsewhere; canonical public-field serializer
termination/length; checked complete-byte public abstraction and statement
projection; nonvacuous strict-model rejection of a binding-suffixed canonical
wire. All committed proofs compiled individually, with permitted axioms.
Only the arithmetic lane's already proved multiplication theorem was reused;
its source cache hashes match. No full replay, runtime, Rust or manifest test
was run or claimed. No Rust/emission/model/toolchain source was changed.

Still owed: full emitted Poseidon oracle projection; every remaining optimised
statement-kernel equivalence; full serialization equation and validated-source
witness; all semantic reader/handed-on-field joins and EquationEndpoint.
No named other-lane hypothesis, new axiom or sorry was introduced. The public
codec mismatch needs the lead's decision; no silent model repair is made.
The concrete next independent proof is the Poseidon projected closure using
pack_three_residuals plus arithmetic lane pack/prepared-dot facts. For the
public finding, next prove the complete emitted byte/length equation using
public_fields_length and a symbolic frontier lemma, then produce a validated
source witness (or reconcile the model binding representation through the lead).

Status: target not yet established.
