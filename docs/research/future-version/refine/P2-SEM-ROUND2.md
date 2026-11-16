# Round 2

Lane P2-SEM; base a970c89ec7386b78e58d66826c73e2b4c341b6da.
Binding lead ruling retained: public parse join STOPPED; model, absPublic,
decodeAfter and finding modules unchanged. No keys created or destroyed.
Read /Users/dominic/ZK/AGENTS.md completely, Round 1 and inventory. Environment
check passed all four pinned source hashes before use. No HOLD before launches.
Reuse: pinned model/emission/environment objects and the hash-checked Round 1
ABS cache by reference. Subsequent launches are serialized; the diagnostic overlap below is recorded. No full manifest replay.

## Exact field bytes

AspisSemanticPublicBytes.lean:13 public_fields_loop_bytes and :63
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

AspisSemanticFrontierBytes.lean:13 fieldBytes_length, :24 array_index_at and
:52 public_frontier_bytes establish respectively symbolic byte length,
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
