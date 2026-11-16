# Round 2

Lane P2-SEM; base a970c89ec7386b78e58d66826c73e2b4c341b6da.
Binding lead ruling retained: public parse join STOPPED; model, absPublic,
decodeAfter and finding modules unchanged. No keys created or destroyed.
Read /Users/dominic/ZK/AGENTS.md completely, Round 1 and inventory. Environment
check passed all four pinned source hashes before use. No HOLD before launches.
Reuse: pinned model/emission/environment objects and the hash-checked Round 1
ABS cache by reference. Subsequent launches are serialized; the diagnostic overlap below is recorded. No full manifest replay.

## Exact field bytes

AspisSemanticPublicBytes.lean:13 public_fields_loop_bytes and :64
public_fields_bytes are local emitted serializer refinements, for arbitrary
canonical field iterator/slice and arbitrary output vector. They prove actual
successful return and exact bytes (append four-byte little-endian encodings in
iteration order). They do not yet equate those bytes to the model codec, prove
the complete public serializer, or close any statement kernel.

Hypotheses: every input field canonical (the named arithmetic domain) and the
exact vector-capacity bound out.length + 4 * remaining_fields <= Usize.max.
Both are caller obligations, neither assumes a serializer result. The iterator
exhaustion case includes starting beyond its end. No platform-width or external
contract hypotheses; no direct wrapping arithmetic sites.

Full statements (source declarations are authoritative):

```lean
public_fields_loop_bytes (it : core.slice.iter.Iter aspis_core.field.M31)
    (out : alloc.vec.Vec U8)
    (hc : ∀ x ∈ it.slice.val, CanonM31 x)
    (hb : out.val.length + 4 * (it.slice.val.length - it.i) ≤ Usize.max) :
    ∃ out', r0.Public.public_bytes.fields_loop it out = .ok (.Ok (), out') ∧
      out'.val = out.val ++ fieldBytes (it.slice.val.drop it.i)

public_fields_bytes (out : alloc.vec.Vec U8) (values : Slice aspis_core.field.M31)
    (hc : ∀ x ∈ values.val, CanonM31 x)
    (hb : out.val.length + 4 * values.val.length ≤ Usize.max) :
    ∃ out', r0.Public.public_bytes.fields out values = .ok (.Ok (), out') ∧
      out'.val = out.val ++ fieldBytes values.val
```

All compile commands, source SHA256/revision, exit, wall, peak RSS, swap,
cgroup limits and complete axiom output are retained in
[P2-SEM-ROUND2-COMPILES.json](P2-SEM-ROUND2-COMPILES.json).
fieldbytes-1 and -2 failed on exposing Slice.from_val; no memory failure.
fieldbytes-3 passed: exit 0, wall 3.57 s, peak RSS 3,101,840 KiB, swap 0;
both audits exactly propext, Classical.choice, Quot.sound. 8 GiB cap,
6 GiB MemoryHigh, MemorySwapMax=0. No external axiom appears.

Status: target not yet established.

## Existing R1 codec correspondence

AspisSemanticByteCodec.lean:12 `m31_le_bytes_model` proves, for every emitted
M31 x with CanonM31 x, `(core.num.U32.to_le_bytes x).val.map byteAbs =
ExactLeafFieldCodec.encodeM31 (absM31 x)`. This is a local source-to-existing-model
codec equality, not a parser or complete public serializer. Canonicality is
the named M31 domain and must be established by callers. No other hypothesis,
wrapping site or opaque external contract occurs.

The proof reuses codec_u32_to_le_bytes, after verifying the three transitive
local dependency source hashes against W/p0/codec/src and W/p0/abs/src;
[P2-SEM-ROUND2-CODEC-CACHE.json](P2-SEM-ROUND2-CODEC-CACHE.json) records those
matches. Add W/p0/codec/objs by reference after the lane and ABS overlays.
No objects were copied. Earlier attempts at direct byte expansion were replaced
with the existing symbolic inverse-law codec proof; all failed receipts retained.
bytecodec-5 passed: exit 0, wall 3.96 s, peak RSS 3,908,372 KiB, swap 0;
axioms exactly propext, Classical.choice, Quot.sound. Exact command, revision,
source hash and capped-scope receipt are in the compile JSON.

## Scalar statement kernel

AspisSemanticScalarKernel.lean:14 `scalar_lanes_refines` identifies the pinned
emitted scalar slots 92–93 with existing R0P.assetScalarLanes. It quantifies
every variant and presence bit, including withdrawal without amount, and
arbitrary canonical four input values. It proves actual successful emitted
return, canonicality of every output cell and literal list equality under
absQM31. This closes this scalar helper only: constructing its inputs from
openings/selectors, packing, full semantic_packed and freeze item 7 remain open.

All four canonicality hypotheses are the named arithmetic domain, required
of callers; unused terms in some branches remain canonical parameters. No
platform-width or external contract hypotheses and no direct wrap sites.

```lean
theorem scalar_lanes_refines (variant : CompiledVariant) (present : Bool)
    (input output privateTerm withdrawalTerm : aspis_core.field.QM31)
    (hi : CanonQM31 input) (ho : CanonQM31 output)
    (hp : CanonQM31 privateTerm) (hw : CanonQM31 withdrawalTerm) :
    ∃ out, scalar_lanes variant present input output privateTerm withdrawalTerm = .ok out ∧
      (∀ x ∈ out.val, CanonQM31 x) ∧
      out.val.map absQM31 = R0P.assetScalarLanes (absVariant variant) present
        (absQM31 input) (absQM31 output) (absQM31 privateTerm) (absQM31 withdrawalTerm)
```

scalarkernel-1 passed: exit 0, wall 4.92 s, peak RSS 3,915,076 KiB, swaps 0;
axioms exactly propext, Classical.choice, Quot.sound. Existing qm31_add_refines
was reused from the hash-checked ABS overlay. No full manifest replay.
Full capped receipt, source hash/revision and exact command in compile JSON.

## Exact frontier serializer

AspisSemanticFrontierBytes.lean:10 fieldBytes_length, :22 array_index_at and
:53 public_frontier_bytes establish respectively symbolic byte length,
bounded emitted array reads and the exact full 20-row emitted frontier
serializer. frontierByteList concatenates fieldBytes of rows 0 through 19 in
ascending order; it evaluates no field values. This is a local emitted helper
refinement, not a full public serializer or R1 parser join.

```lean
theorem public_frontier_bytes (out : alloc.vec.Vec U8) (f : FrontierArray)
    (hc : ∀ i, ∀ x ∈ (arrayAt f i).val, CanonM31 x)
    (hb : out.val.length + 640 ≤ Usize.max) :
    ∃ out', r0.Public.public_bytes.frontier out f = .ok (.Ok (), out') ∧
      out'.val = out.val ++ frontierByteList f
```

Hypotheses: all frontier fields canonical; exact capacity out.length+640 <=
Usize.max. Array-index helper requires its natural model domain i.val<n.val.
No platform-width or external contract hypotheses; no direct wrapping sites.
fieldBytes_length has no hypotheses. All three audited axioms are exactly
propext, Classical.choice, Quot.sound.

frontierbytes-12 passed: exit 0, 36.35 s, peak RSS 3,994,400 KiB, swaps 0.
Attempts 1–11 failed on rewrite exposure, mainly Aeneas.Std.uncurry around
emitted tuple binds; attempt 11 had only a redundant final rfl after the proof
already closed. No memory failure or counterexample. All receipts, including
the diagnostic inspect-1 (which failed only on unsupported #print prefix syntax),
are retained in the compile JSON. The diagnostic source is quarantined and
is not a committed theorem module. No full manifest replay.

## Resource-cadence deviation

The scope_wall receipts show frontierbytes-2 and bytecodec-1 overlapped for
8.195 s (both failed elaborations). Each had its own 8 GiB cap and zero swap,
but this violated the lane's one-scope rule. No memory pressure occurred.
Subsequent calls explicitly collected completion before launching the next;
the task's local compile harness now additionally holds an exclusive lane lock
through upload, capped compile and receipt collection. No unchanged successful
module or full regression was rerun in response. This deviation is retained,
not omitted from the validation record.

## Existing R1 field-block codecs

AspisSemanticFieldBlockCodec.lean identifies the source lists with the existing
model field-block encoders. arrayAt_ofFn is an array representation identity;
fieldBytes_model and fieldArrayBytes_model establish canonical list/array byte
encoding; frontierByteList_model establishes the full frontier byte encoding.
These are codec refinements only, with no parser or terminal-acceptance claim.
The only hypotheses are canonicality of every source field, the named encoder
domain. No width hypothesis or opaque external contract is used.

Full statements:

```lean
-- AspisSemanticFieldBlockCodec.lean:7
theorem arrayAt_ofFn {α : Type} {n : Usize} (a : Array α n) :
    List.ofFn (arrayAt a) = a.val

-- AspisSemanticFieldBlockCodec.lean:14
theorem fieldBytes_model (xs : List aspis_core.field.M31)
    (hc : ∀ x ∈ xs, CanonM31 x) :
    (fieldBytes xs).map byteAbs =
      xs.flatMap (fun x => ExactLeafFieldCodec.encodeM31 (absM31 x))

-- AspisSemanticFieldBlockCodec.lean:25
theorem fieldArrayBytes_model {n : Usize} (a : Array aspis_core.field.M31 n)
    (hc : ∀ x ∈ a.val, CanonM31 x) :
    (fieldBytes a.val).map byteAbs = PublicFieldBlockCodec.encodeFields
      (fun i => absM31 (arrayAt a i))

-- AspisSemanticFieldBlockCodec.lean:42
theorem frontierByteList_model (f : FrontierArray)
    (hc : ∀ i, ∀ x ∈ (arrayAt f i).val, CanonM31 x) :
    (frontierByteList f).map byteAbs = PublicFieldBlockCodec.encodeFrontier (absFrontier f)

```

fieldblock-3 passed: exit 0, wall 12.20 s, peak RSS 3,928,128 KiB, swaps 0;
all four audits exactly propext, Classical.choice, Quot.sound. Attempts 1–2
failed on higher-order map rewriting and a redundant dsimp, with receipts
retained. The field codec and exact frontier helpers were reused by reference.
All source hashes, revisions, commands and resource receipts are in compile JSON.

## Cache and host admission review

[P2-SEM-ROUND2-ABS-CACHE.json](P2-SEM-ROUND2-ABS-CACHE.json) independently
rechecks all ten transitive local arithmetic dependencies used this round
against W/p0/abs/src; all hashes match. Existing objects remain referenced,
not copied. Publicbytes-3 and publicbytes-4 waited at the host load gate;
publicbytes-4 was admitted at 08:10:13 UTC after load fell below 20. At the
ten-minute review, no compile scope had been allocated and no cap was raised.
The admission receipts retain the complete wait history.

The early compile collector records HEAD at receipt collection and an exact
source SHA256; newly written modules were uncommitted overlays. Later launches
freeze the source hash and base HEAD before upload. Receipt argv identifies
all object sets. The imported theorem sources did not change during admission
waits; intervening commits added independent modules/records only.

## Full emitted public byte lists

AspisSemanticPublicSerialization.lean proves public_transfer_bytes and
public_withdrawal_bytes against the actual pinned Public.public_bytes.
transferByteList and withdrawalByteList are explicit ordered concatenations:
variant, anchor, nullifier, asset, recipient flag and optional recipient,
change, amount flag and optional amount, eight-byte next index, snapshot
frontier, next root and next frontier, then pool ++ deployment_domain ++
[destination flag] ++ optional destination. Transfer appends flag 0 and no
destination; withdrawal appends flag 1 and all 32 destination bytes.

These are full emitted serializer refinements to literal source byte lists.
The R1 field/frontier codec equations are proved separately; the final R1
semantic encoding equation still needs the index codec/join. Neither theorem
asserts parsePublic success, validation success, absPublic modification or
any publicParsed join. They require only canonicality of exactly the fields
serialized. All other metadata and byte bindings are arbitrary.

CanonicalTransitionBytes requires canonical live frontier, candidate next root
and candidate next frontier; it says nothing about a serializer result.
The public hc quantifies anchor/nullifier/asset/recipient (transfer)/change/
amount (withdrawal). These are the named canonical arithmetic/encoder domain;
callers owe them. The proof discharges capacity internally: total fixed lengths
are below 1600, below either Usize maximum. No PlatformWord64 or external
contract hypothesis is used; no direct wrapping site occurs in this serializer.

Full statements:

```lean
-- AspisSemanticPublicSerialization.lean:16
theorem frontierByteList_length (f : FrontierArray) : (frontierByteList f).length = 640

-- AspisSemanticPublicSerialization.lean:21
theorem push_byte (out : alloc.vec.Vec U8) (b : U8) (hb : out.val.length < Usize.max) :
    ∃ out', alloc.vec.Vec.push out b = .ok out' ∧ out'.val = out.val ++ [b]

-- AspisSemanticPublicSerialization.lean:46
theorem public_transfer_bytes
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.recipient_commitment.val ++ p.change_commitment.val, CanonM31 x)
    (ht : CanonTransitionBytes t) :
    ∃ out, r0.Public.public_bytes (.Transfer p t) = .ok (.Ok out) ∧
      out.val = transferByteList p t

-- AspisSemanticPublicSerialization.lean:221
theorem public_withdrawal_bytes
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.change_commitment.val ++ [p.amount], CanonM31 x)
    (ht : CanonTransitionBytes t) :
    ∃ out, r0.Public.public_bytes (.Withdrawal p t) = .ok (.Ok out) ∧
      out.val = withdrawalByteList p t

```

publicbytes-5 passed: exit 0, wall 10.01 s, peak RSS 3,997,784 KiB, swaps 0.
All four axiom audits exactly propext, Classical.choice, Quot.sound. The source
hash matches the host .sha256 file. Receipt collection initially raised a
Python NameError; the existing receipt was recovered without rerunning Lean.
Previous failed attempts exposed literal-width bounds, Bool reduction and a
local Vec.new alias; all retained. No memory failure or counterexample.
Full commands/resource limits/source hashes/revisions are in compile JSON.

## Exact 64-bit public index encoding

AspisSemanticIndexCodec.lean proves a symbolic byte extraction lemma for n-byte
bit-vectors and identifies U64.to_le_bytes with the existing PublicIndexListCodec.
absIndex retains x.val in Fin(2^64); it is independent of Usize width. These are
source/library codec refinements, not public parsing or caller validation.
No external contracts or PlatformWord64 assumption are used. le_byte_nat requires
i<n, exactly its byte-index domain; u64_le_bytes_model has no hypotheses.

```lean
-- AspisSemanticIndexCodec.lean:7
theorem le_byte_nat (n : Nat) (v : BitVec (8*n)) (i : Nat) (hi : i < n) :
    (v.toLEBytes[i]!).toNat =
      (v.toNat / 256^i) % 256

-- AspisSemanticIndexCodec.lean:41
theorem u64_le_bytes_model (x : U64) :
    (core.num.U64.to_le_bytes x).val.map byteAbs = PublicIndexListCodec.encode (absIndex x)

```

indexcodec-5 passed: exit 0, wall 5.34 s, peak RSS 3,956,512 KiB, swaps 0;
both audits exactly propext, Classical.choice, Quot.sound. Earlier attempts
failed on dependent byte-index proof rewriting; the replacement uses total
getElem! internally under the proved i<n bound, then transports to the actual
in-bounds byte read. No field/word enumeration: the byte lemma is inductive;
only the eight byte positions of the model index encoder are dispatched.
All failures and final command/source hash/revision/resource receipt retained.

## Symbolic prepared Horner kernel

AspisSemanticHorner.lean proves usize_sub_no_wrap, prepared_horner_refines and
prepared_horner_outside. The generic recurrence is shared by the actual mask,
semantic and Poseidon aggregation loops; the emitted-loop identities and
model composition join are separate next steps. This file is a local arithmetic
recurrence refinement, not complete state_only_selected_mask_value or
composition_parts. It evaluates no concrete coefficient sequence.

Preparation's multiplication invariant is derived from the already proved
prepared_qm31_multiplier_refines, inside the proof. It is never a theorem
hypothesis. Hypotheses: canonical theta and starting accumulator; canonical
coefficient entries and i.val<=n.val on the model's bounded-prefix domain.
The complementary i.val>n.val case aborts at the first coefficient read after
successful multiplication, with no coefficient-canonicality requirement.
All are named arithmetic/index domain preconditions. No external contract or
PlatformWord64 hypothesis occurs. usize_sub_no_wrap requires y.val<=x.val and
proves no unsigned wrap from that order bound, for either platform word width.
The actual loops' decrement guard and index bound supply that order fact.

Full statements:

```lean
-- AspisSemanticHorner.lean:7
theorem usize_sub_no_wrap (x y : Usize) (h : y.val ≤ x.val) :
    (Usize.wrapping_sub x y).val = x.val - y.val

-- AspisSemanticHorner.lean:32
theorem prepared_horner_refines (theta : aspis_core.field.QM31) (ht : CanonQM31 theta) :
    ∃ p, aspis_core.field.PreparedQm31Multiplier.new theta = .ok p ∧
      ∀ (n : Usize) (a : Array aspis_core.field.QM31 n)
        (c : aspis_core.field.QM31) (i : Usize),
        (∀ x ∈ a.val, CanonQM31 x) → CanonQM31 c → i.val ≤ n.val →
        ∃ z, hornerLoop a p c i = .ok z ∧ CanonQM31 z ∧
          absQM31 z = (a.val.take i.val).foldr
            (fun x acc => absQM31 theta * acc + absQM31 x) (absQM31 c)

-- AspisSemanticHorner.lean:105
theorem prepared_horner_outside (theta c : aspis_core.field.QM31)
    (ht : CanonQM31 theta) (hc : CanonQM31 c)
    (n : Usize) (a : Array aspis_core.field.QM31 n) (i : Usize) (hi : n.val < i.val) :
    (do let p ← aspis_core.field.PreparedQm31Multiplier.new theta
        hornerLoop a p c i) = Result.fail .arrayOutOfBounds

```

horner-5 passed: exit 0, wall 5.84 s, peak RSS 3,956,516 KiB, swaps 0;
all three audits exactly propext, Classical.choice, Quot.sound. Attempts 1–4
failed on size aliases, constructor elaboration and typeclass/raw monad bind
normalization, not mathematical counterexamples or memory pressure. All
receipts/commands/source hashes/base revisions are retained in compile JSON.

## Task 1: R1 semantic encoding plus exact binding suffix

AspisSemanticPublicEquation.lean closes the requested byte equation for both
emitted Public variants on canonical serialized fields. transferWire and
withdrawalWire map every semantic field pointwise with absM31/absDigest/
absFrontier and retain the U64 next index via absIndex. The result uses the
**existing, unchanged** SemanticPublicWire.encode. Its suffix is exactly
pool ++ deployment_domain ++ [0] for transfer, and pool ++ deployment_domain
++ [1] ++ destination_token_account for withdrawal, with every source byte
preserved by byteAbs. It proves actual successful emitted return, not a
conditional hypothesis asserting serializer success.

This is a source-to-model serialization refinement with explicit bindings.
It does NOT establish SelChecks.publicParsed, strict parsePublic compatibility,
statement validation, any cryptographic acceptance claim, or EquationEndpoint.
The binding-suffix finding modules, absPublic and decodeAfter remain unchanged;
the public parse join remains STOPPED under the binding lead ruling.

The only hypotheses are the same canonical public fields and transition
fields as public_transfer_bytes/public_withdrawal_bytes; callers owe those
canonicality facts. No validity, parse, success or equation is assumed. There
are no external contracts or PlatformWord64 assumptions. List-length theorems
require no hypotheses and give 1520/1524 bytes for the two complete lists.

Full statements:

```lean
-- AspisSemanticPublicEquation.lean:25
theorem public_transfer_model_bytes
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.recipient_commitment.val ++ p.change_commitment.val, CanonM31 x)
    (ht : CanonTransitionBytes t) :
    ∃ out, r0.Public.public_bytes (.Transfer p t) = .ok (.Ok out) ∧
      out.val.map byteAbs = SemanticPublicWire.encode (transferWire p t) ++
        p.pool.val.map byteAbs ++ p.deployment_domain.val.map byteAbs ++
        [0]

-- AspisSemanticPublicEquation.lean:88
theorem public_withdrawal_model_bytes
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.change_commitment.val ++ [p.amount], CanonM31 x)
    (ht : CanonTransitionBytes t) :
    ∃ out, r0.Public.public_bytes (.Withdrawal p t) = .ok (.Ok out) ∧
      out.val.map byteAbs = SemanticPublicWire.encode (withdrawalWire p t) ++
        p.pool.val.map byteAbs ++ p.deployment_domain.val.map byteAbs ++
        [1] ++ p.destination_token_account.val.map byteAbs

-- AspisSemanticPublicEquation.lean:135
theorem transferByteList_length
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition) : (transferByteList p t).length = 1520

-- AspisSemanticPublicEquation.lean:140
theorem withdrawalByteList_length
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition) : (withdrawalByteList p t).length = 1524

```

publicequation-1 passed: exit 0, wall 15.91 s, peak RSS 3,960,400 KiB, swaps 0;
all four audits exactly propext, Classical.choice, Quot.sound. This dependent
bridge reused the focused serializer/index/field-block proofs; no full replay.
The complete exact command, source hash/base revision and capped receipt are
in the compile JSON. No model/Rust/emission/library/toolchain source changed.

## Selected-mask exponent tables and sparse coefficient shape

AspisSemanticMaskExponents.lean identifies both emitted exponent arrays with
R0P.Mask.factorExponent and maskOnlyFactorExponent on all bounded indices,
and proves exact .arrayOutOfBounds abort for the complementary Usize domain.
The only hypotheses are i.val<16 / i.val<10 (model Fin domains) or their
complements; callers of the lookup must meet the bounded domain. No field
canonicality, width or external contract hypothesis is used.

mask_exponent_23_absent proves the model table-shape fact that neither map
hits 23. Together with the source lookup equations it rules out that target
in either scatter table. It does not yet prove the initialized coefficient
array remains zero there through the full emitted loops; that update invariant
remains owed. No field powers, coefficient arrays or Horner cells are reduced.
Classification: source-to-existing-model lookup refinement plus model sparsity
lemma, not complete maskValue refinement.

```lean
-- AspisSemanticMaskExponents.lean:10
theorem factor_exponents_refines (i : Usize) (hi : i.val < 16) :
    ∃ e, Array.index_usize FACTOR_EXPONENTS i = .ok e ∧
      e.val = (R0P.Mask.factorExponent ⟨i.val, hi⟩).val

-- AspisSemanticMaskExponents.lean:19
theorem mask_only_exponents_refines (i : Usize) (hi : i.val < 10) :
    ∃ e, Array.index_usize MASK_ONLY_FACTOR_EXPONENTS i = .ok e ∧
      e.val = (R0P.Mask.maskOnlyFactorExponent ⟨i.val, hi⟩).val

-- AspisSemanticMaskExponents.lean:27
theorem factor_exponents_outside (i : Usize) (hi : 16 ≤ i.val) :
    Array.index_usize FACTOR_EXPONENTS i = Result.fail .arrayOutOfBounds

-- AspisSemanticMaskExponents.lean:34
theorem mask_only_exponents_outside (i : Usize) (hi : 10 ≤ i.val) :
    Array.index_usize MASK_ONLY_FACTOR_EXPONENTS i = Result.fail .arrayOutOfBounds

-- AspisSemanticMaskExponents.lean:42
theorem mask_exponent_23_absent :
    (∀ i : Fin 16, (R0P.Mask.factorExponent i).val ≠ 23) ∧
    (∀ i : Fin 10, (R0P.Mask.maskOnlyFactorExponent i).val ≠ 23)

```

maskexponents-1 passed: exit 0, wall 5.92 s, peak RSS 4,170,768 KiB, swaps 0.
All five audits are subsets of propext, Classical.choice, Quot.sound; the
sparsity theorem uses only propext and Quot.sound. The small 16/10-way table
index dispatches are evaluated; no large recurrence or generated certificate.
Exact command/source hash/base revision/resource receipt is in compile JSON.

## Emitted mask/composition Horner loops

AspisSemanticHornerLoops.lean identifies each of the pinned composition
semantic loop (24 cells), composition Poseidon loop (4 cells) and selected
mask Horner loop (27 cells) with the compiled generic recurrence. The three
unconditional loop identities cover arbitrary prepared states, accumulators
and indices; they make no arithmetic correctness claim alone.

The three refinement theorems include actual emitted multiplier preparation
and prove successful canonical output equal to the exact prefix foldr for
all canonical theta/linear, accumulator and coefficient arrays and indices
in their respective <=24, <=4, <=27 domains. Those canonicality/index bounds
are caller obligations; none assumes a kernel output, prepared multiplier
contract or the desired result. The complementary index-domain abort follows
by transporting prepared_horner_outside through the unconditional identities.
The decrement no-wrap fact is proved from the positive-index guard, and the
coefficient read is bounded by the stated prefix domain. No width or external
contract hypothesis occurs.

Classification: local emitted aggregation-kernel refinements. They do not
establish the semantic/Poseidon arrays supplied to composition_parts, the
mask coefficient scatter or selected_mask_linears, the entire functions,
or the model terminal equation. The theta-lane order/model polynomial join
remains owed separately.

```lean
-- AspisSemanticHornerLoops.lean:7
theorem composition_semantic_loop_eq (a : Array aspis_core.field.QM31 24#usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (c : aspis_core.field.QM31) (i : Usize) :
    composition_parts_loop0 a p c i = hornerLoop a p c i

-- AspisSemanticHornerLoops.lean:11
theorem composition_poseidon_loop_eq (a : Array aspis_core.field.QM31 4#usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (c : aspis_core.field.QM31) (i : Usize) :
    composition_parts_loop1 a p c i = hornerLoop a p c i

-- AspisSemanticHornerLoops.lean:15
theorem mask_horner_loop_eq (a : Array aspis_core.field.QM31 27#usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (c : aspis_core.field.QM31) (i : Usize) :
    aspis_core.state_only_hiding.state_only_selected_mask_value_loop2 a p c i =
      hornerLoop a p c i

-- AspisSemanticHornerLoops.lean:20
theorem composition_semantic_horner_refines
    (theta c : aspis_core.field.QM31) (a : Array aspis_core.field.QM31 24#usize)
    (i : Usize) (ht : CanonQM31 theta) (hc : CanonQM31 c)
    (ha : ∀ x ∈ a.val, CanonQM31 x) (hi : i.val ≤ 24) :
    ∃ z, (do let p ← aspis_core.field.PreparedQm31Multiplier.new theta
             composition_parts_loop0 a p c i) = .ok z ∧ CanonQM31 z ∧
      absQM31 z = (a.val.take i.val).foldr
        (fun x acc => absQM31 theta * acc + absQM31 x) (absQM31 c)

-- AspisSemanticHornerLoops.lean:32
theorem composition_poseidon_horner_refines
    (theta c : aspis_core.field.QM31) (a : Array aspis_core.field.QM31 4#usize)
    (i : Usize) (ht : CanonQM31 theta) (hc : CanonQM31 c)
    (ha : ∀ x ∈ a.val, CanonQM31 x) (hi : i.val ≤ 4) :
    ∃ z, (do let p ← aspis_core.field.PreparedQm31Multiplier.new theta
             composition_parts_loop1 a p c i) = .ok z ∧ CanonQM31 z ∧
      absQM31 z = (a.val.take i.val).foldr
        (fun x acc => absQM31 theta * acc + absQM31 x) (absQM31 c)

-- AspisSemanticHornerLoops.lean:44
theorem selected_mask_horner_refines
    (linear c : aspis_core.field.QM31) (a : Array aspis_core.field.QM31 27#usize)
    (i : Usize) (ht : CanonQM31 linear) (hc : CanonQM31 c)
    (ha : ∀ x ∈ a.val, CanonQM31 x) (hi : i.val ≤ 27) :
    ∃ z, (do let p ← aspis_core.field.PreparedQm31Multiplier.new linear
             aspis_core.state_only_hiding.state_only_selected_mask_value_loop2 a p c i) =
        .ok z ∧ CanonQM31 z ∧
      absQM31 z = (a.val.take i.val).foldr
        (fun x acc => absQM31 linear * acc + absQM31 x) (absQM31 c)

```

hornerloops-2 passed: exit 0, wall 4.00 s, peak RSS 3,935,652 KiB, swaps 0;
all six audits exactly propext, Classical.choice, Quot.sound. Attempt 1 needed
bind_tc_ok for the new preparation bind, retained in compile JSON. The generic
lemma compiled first, then these emitted consumers; no manifest replay.

## Equality-factor arithmetic for terminal_parts

AspisSemanticEqualityFactor.lean:8 equality_factor_refines proves the exact
emitted callback result and canonicality, with its abstraction equal to one
factor of the model eqValue product. Inputs a and b must be canonical, the
named arithmetic domain; no other hypotheses or external contracts. This is
one source helper, not the complete equality product or terminal_parts.

```lean
theorem equality_factor_refines (a b : aspis_core.field.QM31)
    (ha : CanonQM31 a) (hb : CanonQM31 b) :
    ∃ z, equality_value.closure.Insts.CoreOpsFunctionFnPairQM31QM31QM31.call () (a,b) =
        .ok z ∧ CanonQM31 z ∧
      absQM31 z = 1 - absQM31 a - absQM31 b + absQM31 a * absQM31 b +
        absQM31 a * absQM31 b
```

equalityfactor-2 passed: exit 0, wall 4.32 s, peak RSS 3,104,496 KiB, swaps 0;
audit exactly propext, Classical.choice, Quot.sound. Attempt 1 needed exposure
of Aeneas.Std.uncurry. A dependent equalityvalue-1 was mistakenly launched
before this predecessor was green and failed immediately on the absent
object (0.20 s); its receipt is retained. There was no dependency rebuild,
resource escalation, memory failure or full regression. Further dependent
validation resumed only after equalityfactor-2 passed.

## Complete emitted equality-value helper

AspisSemanticEqualityValue.lean proves the entire pinned equality_value against
R0P.SemSource.eqValue, instantiated at QM31Exact. It establishes actual
successful return, canonical output and equality to the model's ten-factor
product for arbitrary canonical source point arrays. Transport into the
acceptance model's wide carrier and terminal_parts remains a separate join.
No Boolean-point restriction or honest-run input hypothesis is used.

The loop theorem covers every Usize start index: below 10 it evaluates the
remaining factor product, at or beyond 10 it returns the starting product.
Hypotheses are canonicality of all point-array entries and the starting
accumulator, exactly the named field domain. The top theorem requires only
point canonicality. The increment no-wrap proof derives i+1<size from i<10
and either supported word width; no PlatformWord64 or external contract.
No caller point-canonicality fact or terminal/composition refinement is
claimed discharged by this helper.

```lean
-- AspisSemanticEqualityValue.lean:17
theorem equality_loop_refines (a b : PointArray) (product : aspis_core.field.QM31) (i : Usize)
    (ha : ∀ j, CanonQM31 (arrayAt a j)) (hb : ∀ j, CanonQM31 (arrayAt b j))
    (hp : CanonQM31 product) :
    ∃ z, equality_value_loop a b product i = .ok z ∧ CanonQM31 z ∧
      absQM31 z = absQM31 product * ((equalityFactors a b).drop i.val).prod

-- AspisSemanticEqualityValue.lean:65
theorem equality_value_refines (a b : PointArray)
    (ha : ∀ j, CanonQM31 (arrayAt a j)) (hb : ∀ j, CanonQM31 (arrayAt b j)) :
    ∃ z, equality_value a b = .ok z ∧ CanonQM31 z ∧
      absQM31 z = R0P.SemSource.eqValue
        (fun j => absQM31 (arrayAt a j)) (fun j => absQM31 (arrayAt b j))

```

equalityvalue-5 passed: exit 0, wall 9.95 s, peak RSS 4,170,732 KiB, swaps 0;
both audits exactly propext, Classical.choice, Quot.sound. Attempt 2 hit a
200000-heartbeat timeout after broad simplification exposed a ten-factor list
inside a length proof. The replacement uses symbolic List.length_ofFn and a
named decreasing-measure fact; the heartbeat/memory cap was not raised.
Other failures were index-instance exposure, termination normalization and
redundant final tactics. Every receipt/source hash/base revision retained.
The equality factor compiled first; no full manifest or runtime suite ran.

## Selected-mask degree-26 power chain

AspisSemanticMaskPower.lean:9 mask_power_26_refines identifies the entire
emitted addition chain with mathematical exponent 26, retaining symbolic
field values throughout. It proves actual successful return and canonicality.
The only hypothesis is canonical input, the named field arithmetic domain.
No external contract or width fact is assumed. Existing square and multiply
refinements discharge the arithmetic sites; the additional square module's
source hash was checked against the ABS cache and added to the cache record.

```lean
theorem mask_power_26_refines (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    ∃ z, aspis_core.state_only_hiding.mask_power_26 x = .ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x ^ 26
```

This closes the explicit mask power helper, not state_only_selected_mask_value
or its model maskValue join. maskpower-1 passed: exit 0, wall 2.69 s, peak RSS
3,110,600 KiB, swaps 0; audit exactly propext, Classical.choice, Quot.sound.
No concrete powers, generated certificate or full regression were evaluated.
Exact command/source hash/base revision/capped receipt retained in compile JSON.

## Final source and axiom audit

[P2-SEM-ROUND2-FINAL-AUDIT.json](P2-SEM-ROUND2-FINAL-AUDIT.json) records the
full statement, exact final source line, source SHA256, passing attempt and
accepted axiom set for every new theorem, plus the source-only head revision.
It also verifies every final local source hash against both its passing
receipt and the host overlay. This is a compile-free audit, not a rerun.
All theorem axiom sets are subsets of propext, Classical.choice, Quot.sound;
no pinned external axiom appears and no external contract hypothesis is used.
No axiom/opaque declaration, sorry/admit, native_decide or ofReduceBool proof
construct occurs in the new sources. Both verifier emission source hashes
were rechecked against the pin. The lane occupies 8,720,347 bytes, below 3 GiB.
The diagnostic source was moved to the lane quarantine, not deleted.

Final declaration index (full statements and audit output are in the linked JSON):

| Source | Declarations |
|---|---|
| AspisSemanticByteCodec.lean | [m31_le_bytes_model](../lean/refine/AspisSemanticByteCodec.lean#L12) |
| AspisSemanticEqualityFactor.lean | [equality_factor_refines](../lean/refine/AspisSemanticEqualityFactor.lean#L8) |
| AspisSemanticEqualityValue.lean | [equality_loop_refines](../lean/refine/AspisSemanticEqualityValue.lean#L17), [equality_value_refines](../lean/refine/AspisSemanticEqualityValue.lean#L65) |
| AspisSemanticFieldBlockCodec.lean | [arrayAt_ofFn](../lean/refine/AspisSemanticFieldBlockCodec.lean#L7), [fieldBytes_model](../lean/refine/AspisSemanticFieldBlockCodec.lean#L14), [fieldArrayBytes_model](../lean/refine/AspisSemanticFieldBlockCodec.lean#L25), [frontierByteList_model](../lean/refine/AspisSemanticFieldBlockCodec.lean#L42) |
| AspisSemanticFrontierBytes.lean | [fieldBytes_length](../lean/refine/AspisSemanticFrontierBytes.lean#L10), [array_index_at](../lean/refine/AspisSemanticFrontierBytes.lean#L22), [public_frontier_bytes](../lean/refine/AspisSemanticFrontierBytes.lean#L53) |
| AspisSemanticHorner.lean | [usize_sub_no_wrap](../lean/refine/AspisSemanticHorner.lean#L7), [prepared_horner_refines](../lean/refine/AspisSemanticHorner.lean#L32), [prepared_horner_outside](../lean/refine/AspisSemanticHorner.lean#L105) |
| AspisSemanticHornerLoops.lean | [composition_semantic_loop_eq](../lean/refine/AspisSemanticHornerLoops.lean#L7), [composition_poseidon_loop_eq](../lean/refine/AspisSemanticHornerLoops.lean#L11), [mask_horner_loop_eq](../lean/refine/AspisSemanticHornerLoops.lean#L15), [composition_semantic_horner_refines](../lean/refine/AspisSemanticHornerLoops.lean#L20), [composition_poseidon_horner_refines](../lean/refine/AspisSemanticHornerLoops.lean#L32), [selected_mask_horner_refines](../lean/refine/AspisSemanticHornerLoops.lean#L44) |
| AspisSemanticIndexCodec.lean | [le_byte_nat](../lean/refine/AspisSemanticIndexCodec.lean#L7), [u64_le_bytes_model](../lean/refine/AspisSemanticIndexCodec.lean#L41) |
| AspisSemanticMaskExponents.lean | [factor_exponents_refines](../lean/refine/AspisSemanticMaskExponents.lean#L10), [mask_only_exponents_refines](../lean/refine/AspisSemanticMaskExponents.lean#L19), [factor_exponents_outside](../lean/refine/AspisSemanticMaskExponents.lean#L27), [mask_only_exponents_outside](../lean/refine/AspisSemanticMaskExponents.lean#L34), [mask_exponent_23_absent](../lean/refine/AspisSemanticMaskExponents.lean#L42) |
| AspisSemanticMaskPower.lean | [mask_power_26_refines](../lean/refine/AspisSemanticMaskPower.lean#L9) |
| AspisSemanticPublicBytes.lean | [public_fields_loop_bytes](../lean/refine/AspisSemanticPublicBytes.lean#L13), [public_fields_bytes](../lean/refine/AspisSemanticPublicBytes.lean#L62) |
| AspisSemanticPublicEquation.lean | [public_transfer_model_bytes](../lean/refine/AspisSemanticPublicEquation.lean#L25), [public_withdrawal_model_bytes](../lean/refine/AspisSemanticPublicEquation.lean#L88), [transferByteList_length](../lean/refine/AspisSemanticPublicEquation.lean#L135), [withdrawalByteList_length](../lean/refine/AspisSemanticPublicEquation.lean#L140) |
| AspisSemanticPublicSerialization.lean | [frontierByteList_length](../lean/refine/AspisSemanticPublicSerialization.lean#L16), [push_byte](../lean/refine/AspisSemanticPublicSerialization.lean#L21), [public_transfer_bytes](../lean/refine/AspisSemanticPublicSerialization.lean#L46), [public_withdrawal_bytes](../lean/refine/AspisSemanticPublicSerialization.lean#L221) |
| AspisSemanticScalarKernel.lean | [scalar_lanes_refines](../lean/refine/AspisSemanticScalarKernel.lean#L14) |

## Round-2 handoff and remaining obligations

Established: complete canonical emitted Public.public_bytes equations for both
variants as unchanged R1 SemanticPublicWire.encode followed by the exact
binding suffix, with complete list lengths 1520/1524. Also established:
scalar_lanes against assetScalarLanes; model-matching mask exponent lookups
and complementary aborts; symbolic degree-26 mask power; the three actual
mask/composition Horner loops against the exact prefix fold, including the
complementary index abort via the generic recurrence; complete equality_value
against eqValue at QM31Exact. Earlier Round-1 selector/projection/finding
results are reused unchanged, not rerun or relabelled as full kernels.

Retained assumptions are explicit canonical-field domains and bounded indices
for their named model carriers. Preparation behavior, iterator progress,
capacity and the arithmetic no-wrap facts used here are proved, not packaged
as contract hypotheses. Canonicality at actual callers and wide-carrier
transport remain caller/composition obligations. No new cryptographic,
external-library or platform-width assumption was introduced.

Still OPEN: freeze item 7 as a whole, copy tensor finish/endpoint accumulation,
windowed patterns, public-digest and absorption/path/occupancy optimizations,
semantic_packed, boxed point selectors, all raw-limb Poseidon round/prepared-dot
refinements and the complete state-only projected oracle. For the mask,
mul_tower_basis, selected_mask_linears and the exact coefficient scatter-to-
polynomial identity remain, including the source degree-23 zero invariant.
The full state_only_selected_mask_value, composition_parts and terminal_parts
model joins, carried fields and EquationEndpoint remain unproved. The public
parse join remains STOPPED awaiting the separate R-BIND model correction;
that is not a blocker for the independent source kernels.

Next concrete deliverable: prove mask tower-basis multiplication and the two
selected linear forms, then the scatter invariant and compose the already
compiled power/Horner/table lemmas into maskValue. In parallel in the inventory
order (without parallel host scopes), the optimized copy/Poseidon kernels
still need their own source-to-model refinements before composition_parts can
be closed. No success of those joins is assumed here.

Validation actually run: individual focused 4.36.0-rc2 module compiles and
per-theorem axiom audits under 8 GiB/no-swap scopes. Reused: hash-checked ABS,
codec, pinned emission, model and environment objects by reference. No full
frozen manifest, Rust/runtime/adversarial or reproducible-build suite was run.
The diagnostic overlap and early dependent import launch are recorded above.
No Rust, emitted/model/library/toolchain code or wallet key was changed.

Status: target not yet established.

## Lead review of rounds 1-2 (zk-11, 16 November 2026)

Accepted. Round 1 gave the inventory (545 nodes), the Poseidon projection, the selector rows, and the confirmed public-binding finding (now lane R-BIND). Round 2 gave:
- the full emitted public_bytes equation as bytes: the R1 semantic encoding followed by the binding tail, 1520 bytes for a transfer and 1524 for a withdrawal. This matches R-BIND's layout check and is R-BIND's gate 3 input.
- the scalar-lane, mask exponent/power, Horner-loop and equality-value helper refinements.
The public parse join stays with R-BIND. Canonicality and bounded-index preconditions are recorded as caller obligations.
Status: target not yet established.
