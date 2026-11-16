# P0-DIG — digest abstraction and byte-layer bridge

16 November 2026. Status: target not yet established.

Source base: `a24aaaa46a29738a8bde562bfc7b971659b28a0b`; branch
`aspis/p0-dig-20261116`. Rust pin: `3df10bfced17a0b4a4ef65c638c03291e0d46cc5`.
Host lane: `/home/dombarker/project-offloads/future-version-20261111/p0/dig`.
No Rust, emitted Lean, Aeneas library or model file was edited.

## Trust and environment

Read `/Users/dominic/ZK/AGENTS.md` completely, including security sections 1–8.
Read the research branch's trust rows and refinement plan; inspected the pin
record and the pinned Rust `crates/aspis-r1-cost-probe/src/transcript.rs`.
`bash W/p0/env/check_env.sh` passed before proof work: all four supplied verifier
and Pool source hashes matched. Only the verifier emission was imported.
The base environment and objects are reused by reference, with lane objects
first on LEAN_PATH. No object tree was copied or dependency build performed.

`AspisV8R19.SourceDuplexStep.State` is `Fin 32 → Fin 256`, and its existing
`bytes` is `List.ofFn`. `bytesOf` converts these 32 bytes to the emitted Aeneas
`Array U8 32#usize`; `flatten` concatenates the ordered inner slices, preserving
every byte. Unit is the carrier because the actual emitted `SolanaDigest` is
itself Unit. No platform-width hypothesis is used.

`SolanaDigestRealises H` names the exact value contract of RuntimeSha256Value
in research `docs/research/100bit-spend-path-20261013/evidence/pin2-replay-20261111/ASPIS-TRUST-ROWS-20261112.md`.
It is a Prop definition, not an axiom, instance, or claim of satisfiability for
arbitrary H. It must be specialised to the model SHA-256 oracle to instantiate
the runtime row. The F3F comparison of 34,904 digests is reused evidence, not a
proof or an input to any theorem here.

## Deployed-instance audit blocker (task 2)

Attempt DIG-dig-1 included direct proofs that the deployed `digest` and
`digest_into` equal `dig H` under `SolanaDigestRealises H`. Its audit exposed a
conflict with the brief's standard-axioms-only rule: the statement mentions
pinned external declarations, and Lean reports `solana_hash.Hash`,
`solana_sha256_hasher.hashv`, and `solana_hash.Hash.to_bytes` in its axioms.
This persists independently of the unrelated initial byte-name elaboration
error: these externals occur in the statement itself. The emitted bodies of
`digest` and `digest_into` are definitionally identical and ignore the old
buffer, but declaring their contract as a hypothesis does not remove the
opaque declarations from `#print axioms`.

The direct deployed-instance theorems were removed from the deliverable to
respect the stated audit rule. The named contract remains. The old attempt is
retained under the host lane's quarantine. No generic callback was substituted
and presented as the concrete deployed theorem. Owner clarification was
requested; absent explicit relaxation, task 2 remains blocked. This is an
audit-policy incompatibility, not a mathematical counterexample to the runtime
contract, and no runtime row has been silently discharged.

The blocked statements (not committed as Lean theorems) are exactly:

```lean
theorem solana_digest_eq (H : Oracle) (runtime : SolanaDigestRealises H)
    (self : SolanaDigest) (parts : Parts) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32.digest self parts =
      (dig H).digest () parts

theorem solana_digest_into_eq (H : Oracle) (runtime : SolanaDigestRealises H)
    (self : SolanaDigest) (parts : Parts) (old : DigestBytes) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into self parts old =
      (dig H).digest_into () parts old
```

Their sole logical hypothesis is the requested named RuntimeSha256Value
contract. No extra premise is proposed. Their failure to meet the audit rule
is not repaired by changing the target to a callback theorem. The exact pinned
external declarations are TypesExternal_Template.lean:69 (`Hash`) and
FunsExternal_Template.lean:242 (`to_bytes`), :338 (`hashv`).

## Trace design (task 3)

`DigCode` exposes finite pure returns, failures, divergence, and digest calls.
Its `run` interpreter uses the emitted `Digest32 Unit` instance and Result bind.
Its `program` interpreter uses the EXISTING `MemoizedProgramLaw.Program`,
issuing precisely `flatten parts` at every call. `trace` projects the issued
input/reply list to inputs without deduplication. Generic interpreter and bind
lemmas are proved by induction on this syntax. A failed or divergent prefix
never evaluates its continuation. The successful-prefix trace concatenation
lemma takes an explicit successful-prefix equality as the lemma schema requires.

This is an explicit reification interface, not an automatic instrumentation of
an arbitrary Lean function. For each concrete transcript method the call syntax
was transcribed bind by bind from the pinned emission, and `*_source` proves
its value interpreter equals that emitted function for EVERY digest instance.
The displayed syntax has the same digest sites and continuations as the
emission: absorb has one call; block calls absorb, then squeeze, then advance
from the SAME absorbed prestate; new has one start call; resume has no call.
These source equations alone would not justify traces of arbitrary opaque
functions: extensional value equality cannot recover discarded calls. The
concrete trace claims refer to this inspected reification and its existing-model
Program interpreter. No whole-verifier trace transport is claimed.

## Transcript/model correspondence (task 4)

The model does have the required byte steps. `RawTranscriptFrameBytes.absorb`
expects an already-framed message; `SelectedTranscriptParams.enc` is identity.
`OraclePortCompactDraft.framed` and `rowBytes` prepend the four little-endian
length bytes. Thus the source payload must be mapped to `lengthBytes length ++
payload`, not passed to model absorb unchanged. `SourceDuplexStep.step` reads
squeeze and advance at the same prestate. `RawTranscriptFrameBytes.reseed`
uses the 29-byte opening domain and the variant tag, matching Transcript.new.
Resume is continuation from the saved state, without a new query.

The raw byte results do not establish row-specific payload validity, state
provenance from a saved verifier checkpoint, field sampling, scalar/scalar_k,
queries, parser correctness, row-33 field values, the full R33 protocol run,
acceptance transport, or the security bound for the pinned release.

## Validation and theorem statements

Final validation inventory and exact statements follow below.

## Hypothesis audit

All declarations are width-generic. No PlatformWord64 premise, field contract,
parser contract, or canonicality assumption was introduced. Oracle H and the
byte and syntax arguments are universally quantified data, not assertions.
`DigCode.trace_bind` has precisely the explicit success premise required by the
brief's compositional schema; it is not asserted for a concrete arbitrary
emitted function without proving that premise. `absorb_no_wrap` and the final
absorb/block refinement statements name `row.val < 96`, the caller-domain bound
explicitly named by the S1 worklist in the brief and trust/refinement records.
This bound must be discharged at concrete callers (the pinned calls use rows
at most 39); this lane does not prove the caller schedule. No payload-length
premise is needed: the four-byte model encoding, like the emitted u32 cast,
retains exactly the low 32 bits.

The named runtime contract is retained and uninstantiated. The blocked task-2
statements would have that single trust-row hypothesis; they are not claimed as
proved deliverables under the current axioms policy.

## Failed proof approaches retained

DIG-dig-1: ambiguous `Byte` resolved by qualifying the model carrier; separately
exposed the runtime-external audit issue described above. DIG-transcript-1:
Result's pure binds do not reduce by bare `rfl`; replaced with explicit monad
simplification, without changing any statement or call. DIG-frames-1 through
DIG-frames-5: namespace alias syntax, an opaque size constant, constructor type
inference, and recursive byte-conversion expansion errors. The recursive
expansion was replaced with a fixed four-byte/base-case expansion, not a larger
cap or heartbeat budget. No memory-pressure failure occurred. The failed
elaborations' `sorryAx` audit entries are error-recovery artifacts, not accepted
proofs and not present in any committed source.

DIG-frames-6 was held BEFORE launch (04:41 UTC); there is no compile receipt for
it. The source staged at that point has hash
`bd428a0b7e3db4acdf0f269881c6122fcf9bd271e6f65f72ceff36aaed2a5d5e`.

The HOLD was observed before every subsequent launch and polled at approximately
three-minute intervals (no compile ran while it existed). It cleared at the
05:32:11 UTC check. DIG-frames-7 to DIG-frames-11 resolved tactic syntax,
constant-byte normalisation and explicit natural-number projection of the four
U32 byte equations. DIG-frames-12 is the accepted final frame compile. These
were small symbolic proof changes, never larger-cap retries. The final source
retains harmless unused-simp-argument warnings; no elaboration errors remain.

## Established scope and remaining work

Task 1: the total ideal digest and exact default buffer-overwrite facts are
proved. Task 2: the named runtime contract is defined; the concrete deployed
instance equality theorems are blocked by the audit-rule conflict above.
Task 3: the finite call-syntax interpreter, result projection and ordered trace
composition lemmas are proved. Task 4: the four byte-layer methods have source
value equations for every digest instance, exact reified eval views, and frame,
state and ordered reified-query refinements under dig H. The bounded absorb and
block conclusions also prove the no-wrap fact from row < 96. The 32-bit length
cast is handled exactly for arbitrary slice lengths, not silently bounded.

The existing raw-model helpers and SourceDuplexStep are the model interfaces
used here. Instantiation in the full R33 sampler additionally needs the existing
bounded Message/Addr carriers, caller schedule, and prefix-state provenance;
those are not inferred from these local raw-byte statements. In particular no
whole-verifier acceptance or collision/charge transport is claimed. The
reification is manually matched to the emitted bind structure as described
above; an automatic extraction checker for arbitrary Lean functions is not
provided or assumed as a new runtime trust row.

Validation run: the four final module versions compiled on the pinned verifier
LEAN_PATH in separate capped focused attempts, with an axioms audit of every
new theorem. Reused: pinned emission objects, model objects, Aeneas/Mathlib
objects and the verifier-only environment. No package-wide replay, runtime
suite, Rust build, generated certificate build or unchanged full regression was
run. Host lane footprint at final inspection: 1.7 MiB. No keys were created,
modified or cleaned up.

Next deliverable: resolve the explicit SDK-external audit policy for task 2,
then compose these byte-layer facts with the caller-domain and bounded-message
proofs in the downstream R33/field lanes. Status: target not yet established.

## Exact final theorem statements

Definitions, imports and namespaces are in the cited sources; Byte/State/Parts/
DigestBytes/Oracle and the Result semantics are audited above. In DigCode,
`α β : Type` are implicitly universally quantified, as declared by the source's
`variable` command. Data arguments are not logical assumptions. Each header
below is copied exactly from the final source; its full proof is at the link.

### AspisDig.lean

Source SHA-256: `1a8f94f563a791b2958646c341db7bcfc77700131b17d0bae8d6f464cc411aab`. Abstraction satisfiability/local source-helper; not the deployed runtime contract.

`dig_total` — [AspisDig.lean:30](../lean/refine/AspisDig.lean#L30).

Ideal digest returns the specified ok value for every input; abstraction satisfiability, not runtime realisation.

```lean
theorem dig_total (H : Oracle) (parts : Parts) :
    (dig H).digest () parts = .ok (bytesOf (H (flatten parts)))
```

`dig_into_total` — [AspisDig.lean:33](../lean/refine/AspisDig.lean#L33).

Ideal digest_into returns the specified ok value for every old buffer; abstraction satisfiability, not runtime realisation.

```lean
theorem dig_into_total (H : Oracle) (parts : Parts) (old : DigestBytes) :
    (dig H).digest_into () parts old = .ok (bytesOf (H (flatten parts)))
```

`dig_into_default` — [AspisDig.lean:36](../lean/refine/AspisDig.lean#L36).

Ideal digest_into equals the actual emitted trait default; local source-helper, not a deployed-instance theorem.

```lean
theorem dig_into_default (H : Oracle) (parts : Parts) (old : DigestBytes) :
    (dig H).digest_into () parts old =
      aspis_core.digest.Digest32.digest_into.default (dig H) () parts old
```

`dig_into_ignores_old` — [AspisDig.lean:40](../lean/refine/AspisDig.lean#L40).

Old buffer contents do not affect the ideal result; abstraction helper, not a runtime proof.

```lean
theorem dig_into_ignores_old (H : Oracle) (parts : Parts) (a b : DigestBytes) :
    (dig H).digest_into () parts a = (dig H).digest_into () parts b
```

### AspisDigBridge.lean

Source SHA-256: `31403664fdd471bfdc3aa7160783df2b29f02a634be53bc3ae38dd98334bf5f2`. Generic model/interpreter lemma; not a concrete emitted verifier refinement.

`run_bind` — [AspisDigBridge.lean:47](../lean/refine/AspisDigBridge.lean#L47).

Result interpretation respects sequential composition for any digest instance; generic interpreter lemma, not a concrete source trace.

```lean
theorem run_bind (D : aspis_core.digest.Digest32 Unit)
    (p : DigCode α) (k : α → DigCode β) :
    run D (bind p k) = (do let a ← run D p; run D (k a))
```

`eval_value` — [AspisDigBridge.lean:56](../lean/refine/AspisDigBridge.lean#L56).

The existing model Program interpreter returns the ideal code value; generic model bridge, not arbitrary-function reification.

```lean
theorem eval_value (H : Oracle) (p : DigCode α) :
    (eval H p.program).2 = run (dig H) p
```

`trace_call` — [AspisDigBridge.lean:64](../lean/refine/AspisDigBridge.lean#L64).

One call contributes exactly its flattened input before its continuation; generic trace lemma, not a verifier query-count bound.

```lean
theorem trace_call (H : Oracle) (ps : Parts) (next : DigestBytes → DigCode α) :
    trace H (.call ps next) = flatten ps :: trace H (next (bytesOf (H (flatten ps))))
```

`trace_bind` — [AspisDigBridge.lean:69](../lean/refine/AspisDigBridge.lean#L69).

A successful prefix concatenates its trace with the continuation trace; generic schema with explicit success premise, not a concrete successful-prefix proof.

```lean
theorem trace_bind (H : Oracle) (p : DigCode α) (k : α → DigCode β)
    (a : α) (success : run (dig H) p = .ok a) :
    trace H (bind p k) = trace H p ++ trace H (k a)
```

### AspisDigFrames.lean

Source SHA-256: `1db08d76f5f55cb2cc06c68cfa80f24197462b0d4e33a85206acfbb7f0667a40`. Byte abstraction/frame helper or byte-layer refinement under dig H; not a full R33 protocol or acceptance theorem.

`byte_roundtrip` — [AspisDigFrames.lean:11](../lean/refine/AspisDigFrames.lean#L11).

Model bytes round-trip through emitted U8; abstraction helper, not a cryptographic statement.

```lean
theorem byte_roundtrip (b : AspisV8R19.DuplexFrames.Byte) : byteOf (u8Of b) = b
```

`bytesOf_bytes` — [AspisDigFrames.lean:15](../lean/refine/AspisDigFrames.lean#L15).

The output-array byte list equals the model State byte list; abstraction correspondence, not an oracle realisation.

```lean
theorem bytesOf_bytes (s : State) : arrayBytes (bytesOf s) = bytes s
```

`absorb_no_wrap` — [AspisDigFrames.lean:18](../lean/refine/AspisDigFrames.lean#L18).

The emitted row addition is ordinary addition under row < 96; source arithmetic helper, not a caller-bound proof.

```lean
theorem absorb_no_wrap (row : U8) (bounded : row.val < 96) :
    (U8.wrapping_add 160#u8 row).val = 160 + row.val
```

`tagged_frame` — [AspisDigFrames.lean:23](../lean/refine/AspisDigFrames.lean#L23).

The emitted tagged digest parts flatten to state bytes followed by the tag; byte source-helper, not a full protocol step.

```lean
theorem tagged_frame (state : DigestBytes) (tag : U8) :
    flatten (taggedParts state tag) = arrayBytes state ++ [byteOf tag]
```

`start_frame` — [AspisDigFrames.lean:27](../lean/refine/AspisDigFrames.lean#L27).

The emitted start parts flatten to the existing opening-domain/tag/state frame; byte source-helper, not checkpoint provenance.

```lean
theorem start_frame (state : DigestBytes) (variant : Variant) :
    flatten (newParts state variant) =
      AspisR1.RawTranscriptFrameBytes.openingDomain ++ [byteOf (variantTag variant)] ++ arrayBytes state
```

`u32_bytes` — [AspisDigFrames.lean:34](../lean/refine/AspisDigFrames.lean#L34).

The emitted U32 little-endian conversion equals the model length encoding; symbolic byte source-helper, not field encoding.

```lean
theorem u32_bytes (n : U32) :
    (core.num.U32.to_le_bytes n).val.map byteOf = AspisR1.RawTranscriptFrameBytes.lengthBytes n.val
```

`lengthBytes_mod32` — [AspisDigFrames.lean:72](../lean/refine/AspisDigFrames.lean#L72).

The model length encoding depends only on the low 32 bits; model arithmetic lemma, not a source acceptance theorem.

```lean
theorem lengthBytes_mod32 (n : Nat) :
    AspisR1.RawTranscriptFrameBytes.lengthBytes (n % 2^32) =
      AspisR1.RawTranscriptFrameBytes.lengthBytes n
```

`absorb_frame` — [AspisDigFrames.lean:81](../lean/refine/AspisDigFrames.lean#L81).

The emitted absorb parts equal the existing raw model absorb on the length-prefixed payload; byte refinement, not bounded Message construction.

```lean
theorem absorb_frame (s : State) (row : U8) (payload : Slice U8) :
    flatten (absorbParts ⟨bytesOf s, ()⟩ row payload) =
      AspisR1.RawTranscriptFrameBytes.absorb s row.val
        (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++
          payload.val.map byteOf)
```

`absorb_refines` — [AspisDigFrames.lean:99](../lean/refine/AspisDigFrames.lean#L99).

Ideal emitted absorb returns the matching state and its inspected reification has the matching ordered input; includes no-wrap, not caller scheduling or full-model acceptance.

```lean
theorem absorb_refines (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) :
    let q := AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)
    aspis_r1_cost_probe.transcript.Transcript.absorb (dig H) ⟨bytesOf s, ()⟩ row payload =
        .ok ⟨bytesOf (H q), ()⟩ ∧
      DigCode.trace H (absorb ⟨bytesOf s, ()⟩ row payload) = [q] ∧
      (U8.wrapping_add 160#u8 row).val = 160 + row.val
```

`block_refines` — [AspisDigFrames.lean:112](../lean/refine/AspisDigFrames.lean#L112).

Ideal emitted block returns the SourceDuplexStep outputs and its inspected reification has the three matching ordered inputs; includes no-wrap, not sampling or whole-verifier transport.

```lean
theorem block_refines (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) :
    let q := AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)
    let a := H q
    aspis_r1_cost_probe.transcript.Transcript.block (dig H) ⟨bytesOf s, ()⟩ row payload =
        .ok (bytesOf (step H a).1, ⟨bytesOf (step H a).2, ()⟩) ∧
      DigCode.trace H (block ⟨bytesOf s, ()⟩ row payload) =
        [q, squeeze (bytes a), AspisV8R19.DuplexFrames.advance (bytes a)] ∧
      (U8.wrapping_add 160#u8 row).val = 160 + row.val
```

`start_refines` — [AspisDigFrames.lean:131](../lean/refine/AspisDigFrames.lean#L131).

Ideal emitted new returns the hash of the existing raw reseed frame and its inspected reification issues that single input; byte refinement, not semantic-public initialisation.

```lean
theorem start_refines (H : Oracle) (s : State) (variant : Variant) :
    let q := AspisR1.RawTranscriptFrameBytes.reseed (byteOf (variantTag variant)) s
    aspis_r1_cost_probe.transcript.Transcript.new (dig H) () (bytesOf s) variant =
        .ok ⟨bytesOf (H q), ()⟩ ∧
      DigCode.trace H (start (bytesOf s) variant) = [q]
```

`resume_refines` — [AspisDigFrames.lean:142](../lean/refine/AspisDigFrames.lean#L142).

Ideal emitted resume returns the unchanged state and its inspected reification issues no input; byte refinement, not saved-state provenance.

```lean
theorem resume_refines (H : Oracle) (s : State) :
    aspis_r1_cost_probe.transcript.Transcript.resume (dig H) () (bytesOf s) =
        .ok ⟨bytesOf s, ()⟩ ∧
      DigCode.trace H (resume (bytesOf s)) = []
```

### AspisDigTranscript.lean

Source SHA-256: `8dd4cc13909b5e6aa06ec044bb06d6a49f67d1468545c4b3cf43569859ec669e`. Source-helper value equation or reified-model view; trace provenance uses the displayed inspected call syntax.

`absorb_source` — [AspisDigTranscript.lean:57](../lean/refine/AspisDigTranscript.lean#L57).

The reified absorb value interpreter equals the pinned emitted method for every digest instance; source-helper, not by itself a trace theorem.

```lean
theorem absorb_source (D : aspis_core.digest.Digest32 Unit)
    (self : T) (row : U8) (payload : Slice U8) :
    (absorb self row payload).run D =
      aspis_r1_cost_probe.transcript.Transcript.absorb D self row payload
```

`block_source` — [AspisDigTranscript.lean:63](../lean/refine/AspisDigTranscript.lean#L63).

The reified block value interpreter equals the pinned emitted method for every digest instance; source-helper, not by itself a trace theorem.

```lean
theorem block_source (D : aspis_core.digest.Digest32 Unit)
    (self : T) (row : U8) (payload : Slice U8) :
    (block self row payload).run D =
      aspis_r1_cost_probe.transcript.Transcript.block D self row payload
```

`resume_source` — [AspisDigTranscript.lean:70](../lean/refine/AspisDigTranscript.lean#L70).

The reified resume value interpreter equals the pinned emitted method; source-helper, not checkpoint provenance.

```lean
theorem resume_source (D : aspis_core.digest.Digest32 Unit) (state : DigestBytes) :
    (resume state).run D =
      aspis_r1_cost_probe.transcript.Transcript.resume D () state
```

`start_source` — [AspisDigTranscript.lean:74](../lean/refine/AspisDigTranscript.lean#L74).

The reified start value interpreter equals pinned Transcript.new for every digest instance; source-helper, not semantic-public initialisation.

```lean
theorem start_source (D : aspis_core.digest.Digest32 Unit)
    (state : DigestBytes) (variant : Variant) :
    (start state variant).run D =
      aspis_r1_cost_probe.transcript.Transcript.new D () state variant
```

`resume_view` — [AspisDigTranscript.lean:82](../lean/refine/AspisDigTranscript.lean#L82).

Resume has the displayed zero-query model view; reified-model theorem, not a full transcript run.

```lean
theorem resume_view (H : Oracle) (state : DigestBytes) :
    eval H (resume state).program = ([], .ok ⟨state, ()⟩)
```

`absorb_view` — [AspisDigTranscript.lean:85](../lean/refine/AspisDigTranscript.lean#L85).

Absorb has exactly the displayed one-query/input-reply view; reified-model theorem, not bounded-message validity.

```lean
theorem absorb_view (H : Oracle) (self : T) (row : U8) (payload : Slice U8) :
    eval H (absorb self row payload).program =
      ([(flatten (absorbParts self row payload), H (flatten (absorbParts self row payload)))],
       .ok {self with state
```

`block_view` — [AspisDigTranscript.lean:90](../lean/refine/AspisDigTranscript.lean#L90).

Block has the displayed three ordered input-reply pairs and result; reified-model theorem, not field sampling.

```lean
theorem block_view (H : Oracle) (self : T) (row : U8) (payload : Slice U8) :
    let q := flatten (absorbParts self row payload)
    let a
```

`start_view` — [AspisDigTranscript.lean:99](../lean/refine/AspisDigTranscript.lean#L99).

Start has the displayed one-query/input-reply view; reified-model theorem, not the semantic protocol.

```lean
theorem start_view (H : Oracle) (state : DigestBytes) (variant : Variant) :
    let q := flatten (newParts state variant)
    eval H (start state variant).program = ([(q,H q)], .ok ⟨bytesOf (H q), ()⟩)
```

## Compile receipts

Every launched compile used Lean 4.36.0-rc2, `-j1 -M7000 -DElab.async=false`,
`FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 120 ...`, after a HOLD check.
The scope limits were MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0.
The wrapper records and checks aggregate host reservation before admission.
All source revisions were base `a24aaaa46a29738a8bde562bfc7b971659b28a0b`
plus the precisely hashed lane overlay below. A failed compile is not validation.

| Attempt | Exit | Wall | Peak RSS KiB | Swaps | Cgroup peak bytes |
|---|---:|---|---:|---:|---:|
| DIG-dig-1 | 1 | 0:01.85 | 2695788 | 0 | 235212800 |
| DIG-dig-2 | 0 | 0:02.06 | 2711080 | 0 | 247308288 |
| DIG-bridge-1 | 0 | 0:01.49 | 2740532 | 0 | 272531456 |
| DIG-transcript-1 | 1 | 0:02.35 | 4148612 | 0 | 350945280 |
| DIG-transcript-2 | 0 | 0:02.10 | 4166732 | 0 | 369278976 |
| DIG-frames-1 | 1 | 0:20.18 | 4248916 | 0 | 457961472 |
| DIG-frames-2 | 1 | 0:02.18 | 4151316 | 0 | 353284096 |
| DIG-frames-3 | 1 | 0:02.34 | 4150528 | 0 | 354840576 |
| DIG-frames-4 | 1 | 0:02.32 | 4150052 | 0 | 355299328 |
| DIG-frames-5 | 1 | 0:57.16 | 4559016 | 0 | 786264064 |
| DIG-frames-7 | 1 | 0:01.96 | 4161936 | 0 | 361963520 |
| DIG-frames-8 | 1 | 0:02.05 | 4162960 | 0 | 362336256 |
| DIG-frames-9 | 1 | 0:02.67 | 4138284 | 0 | 337096704 |
| DIG-frames-10 | 1 | 0:02.70 | 4138052 | 0 | 337518592 |
| DIG-frames-11 | 1 | 0:02.61 | 4139088 | 0 | 339197952 |
| DIG-frames-12 | 0 | 0:02.43 | 4172024 | 0 | 374861824 |

### DIG-dig-1

Target: `/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDig.lean`. Source SHA-256: `c7ed67c966f8c1fe7e214b34bda0e604a691461c6edeb22514dc5a874649d41e`.

Receipt: `W/receipts/DIG-dig-1/`. Exact wrapped argv (one argument per line):

```text
env
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
-j1
-M7000
-DElab.async=false
-o
/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs/AspisDig.olean
/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDig.lean
```

`#print axioms` output (FAILED elaboration; not accepted):

```text
'AspisRefine.dig_total' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.dig_into_total' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.dig_into_default' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.dig_into_ignores_old' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.solana_digest_eq' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_sha256_hasher.hashv,
 solana_hash.Hash.to_bytes]
'AspisRefine.solana_digest_into_eq' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_sha256_hasher.hashv,
 solana_hash.Hash.to_bytes]
```


### DIG-dig-2

Target: `/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDig.lean`. Source SHA-256: `1a8f94f563a791b2958646c341db7bcfc77700131b17d0bae8d6f464cc411aab`.

Receipt: `W/receipts/DIG-dig-2/`. Exact wrapped argv (one argument per line):

```text
env
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
-j1
-M7000
-DElab.async=false
-o
/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs/AspisDig.olean
/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDig.lean
```

`#print axioms` output:

```text
'AspisRefine.dig_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.dig_into_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.dig_into_default' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.dig_into_ignores_old' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### DIG-bridge-1

Target: `/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigBridge.lean`. Source SHA-256: `31403664fdd471bfdc3aa7160783df2b29f02a634be53bc3ae38dd98334bf5f2`.

Receipt: `W/receipts/DIG-bridge-1/`. Exact wrapped argv (one argument per line):

```text
env
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
-j1
-M7000
-DElab.async=false
-o
/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs/AspisDigBridge.olean
/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigBridge.lean
```

`#print axioms` output:

```text
'AspisRefine.DigCode.run_bind' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.DigCode.eval_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.DigCode.trace_call' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.DigCode.trace_bind' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### DIG-transcript-1

Target: `/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigTranscript.lean`. Source SHA-256: `53b59c7cf76bd0e3e1915cffaf32ee41c3aa68ded8af009127ee744e85f1df6a`.

Receipt: `W/receipts/DIG-transcript-1/`. Exact wrapped argv (one argument per line):

```text
env
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
-j1
-M7000
-DElab.async=false
-o
/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs/AspisDigTranscript.olean
/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigTranscript.lean
```

`#print axioms` output (FAILED elaboration; not accepted):

```text
'AspisRefine.Transcript.absorb_source' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.block_source' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.resume_source' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_source' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.resume_view' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_view' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.block_view' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_view' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### DIG-transcript-2

Target: `/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigTranscript.lean`. Source SHA-256: `8dd4cc13909b5e6aa06ec044bb06d6a49f67d1468545c4b3cf43569859ec669e`.

Receipt: `W/receipts/DIG-transcript-2/`. Exact wrapped argv (one argument per line):

```text
env
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
-j1
-M7000
-DElab.async=false
-o
/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs/AspisDigTranscript.olean
/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigTranscript.lean
```

`#print axioms` output:

```text
'AspisRefine.Transcript.absorb_source' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.block_source' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.resume_source' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_source' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.resume_view' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_view' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.block_view' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_view' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### DIG-frames-1

Target: `/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean`. Source SHA-256: `99a21caa22a058ad8ccd9cd08697b05dbee2e72bd29457d7cc195ac439681dda`.

Receipt: `W/receipts/DIG-frames-1/`. Exact wrapped argv (one argument per line):

```text
env
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
-j1
-M7000
-DElab.async=false
-o
/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs/AspisDigFrames.olean
/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean
```

`#print axioms` output (FAILED elaboration; not accepted):

```text
'AspisRefine.Transcript.F.byte_roundtrip' depends on axioms: [propext]
'AspisRefine.Transcript.F.bytesOf_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.F.absorb_no_wrap' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.F.tagged_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.F.start_frame' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.F.u32_bytes' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```


### DIG-frames-2

Target: `/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean`. Source SHA-256: `51535409db7b986656c67154e5bc8e01fc3c4f556c9f0662dcb1b5778a22da06`.

Receipt: `W/receipts/DIG-frames-2/`. Exact wrapped argv (one argument per line):

```text
env
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
-j1
-M7000
-DElab.async=false
-o
/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs/AspisDigFrames.olean
/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean
```

`#print axioms` output (FAILED elaboration; not accepted):

```text
'AspisRefine.Transcript.byte_roundtrip' depends on axioms: [propext]
'AspisRefine.Transcript.bytesOf_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_no_wrap' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.tagged_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.u32_bytes' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```


### DIG-frames-3

Target: `/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean`. Source SHA-256: `9ac1bfa593927e9828e3e82f0c1c54f6d47f854224a797a536c3d3fa20aacffb`.

Receipt: `W/receipts/DIG-frames-3/`. Exact wrapped argv (one argument per line):

```text
env
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
-j1
-M7000
-DElab.async=false
-o
/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs/AspisDigFrames.olean
/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean
```

`#print axioms` output (FAILED elaboration; not accepted):

```text
'AspisRefine.Transcript.byte_roundtrip' depends on axioms: [propext]
'AspisRefine.Transcript.bytesOf_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.tagged_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.u32_bytes' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```


### DIG-frames-4

Target: `/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean`. Source SHA-256: `5b0caffe735e3b36784937bb819fa95e69db3cd2f8d819ae6e6654899c7076dd`.

Receipt: `W/receipts/DIG-frames-4/`. Exact wrapped argv (one argument per line):

```text
env
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
-j1
-M7000
-DElab.async=false
-o
/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs/AspisDigFrames.olean
/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean
```

`#print axioms` output (FAILED elaboration; not accepted):

```text
'AspisRefine.Transcript.byte_roundtrip' depends on axioms: [propext]
'AspisRefine.Transcript.bytesOf_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.tagged_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.u32_bytes' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```


### DIG-frames-5

Target: `/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean`. Source SHA-256: `4b728e12c9de50cc1c1527de9b9d7aaf93a5c6ddc6fb7bef00176235f6682e47`.

Receipt: `W/receipts/DIG-frames-5/`. Exact wrapped argv (one argument per line):

```text
env
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
-j1
-M7000
-DElab.async=false
-o
/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs/AspisDigFrames.olean
/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean
```

`#print axioms` output (FAILED elaboration; not accepted):

```text
'AspisRefine.Transcript.byte_roundtrip' depends on axioms: [propext]
'AspisRefine.Transcript.bytesOf_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.tagged_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.u32_bytes' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```


### DIG-frames-7

Target: `/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean`. Source SHA-256: `2d8bdc8887375f38034b71016394ec2dbf602f72e3a51faf3acb9eb4d55bfe26`.

Receipt: `W/receipts/DIG-frames-7/`. Exact wrapped argv (one argument per line):

```text
env
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
-j1
-M7000
-DElab.async=false
-o
/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs/AspisDigFrames.olean
/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean
```

`#print axioms` output (FAILED elaboration; not accepted):

```text
'AspisRefine.Transcript.byte_roundtrip' depends on axioms: [propext]
'AspisRefine.Transcript.bytesOf_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.tagged_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.u32_bytes' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.lengthBytes_mod32' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_frame' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_refines' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.block_refines' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.resume_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### DIG-frames-8

Target: `/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean`. Source SHA-256: `7e9172ad734e28dcf05cca893c981af03c142fc361b58c78a6d63160f9e722e8`.

Receipt: `W/receipts/DIG-frames-8/`. Exact wrapped argv (one argument per line):

```text
env
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
-j1
-M7000
-DElab.async=false
-o
/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs/AspisDigFrames.olean
/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean
```

`#print axioms` output (FAILED elaboration; not accepted):

```text
'AspisRefine.Transcript.byte_roundtrip' depends on axioms: [propext]
'AspisRefine.Transcript.bytesOf_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.tagged_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.u32_bytes' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.lengthBytes_mod32' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_frame' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_refines' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.block_refines' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.resume_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### DIG-frames-9

Target: `/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean`. Source SHA-256: `6a78eec6d042f6bb8d3448b90455cee884d6cdde9b5aa8d1df804c8942db3e68`.

Receipt: `W/receipts/DIG-frames-9/`. Exact wrapped argv (one argument per line):

```text
env
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
-j1
-M7000
-DElab.async=false
-o
/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs/AspisDigFrames.olean
/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean
```

`#print axioms` output (FAILED elaboration; not accepted):

```text
'AspisRefine.Transcript.byte_roundtrip' depends on axioms: [propext]
'AspisRefine.Transcript.bytesOf_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.tagged_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.u32_bytes' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.lengthBytes_mod32' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_frame' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_refines' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.block_refines' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.resume_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### DIG-frames-10

Target: `/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean`. Source SHA-256: `998a3dd8df582990abb51893a340381ceef73d9a8a84b41295fa369c7a0e8589`.

Receipt: `W/receipts/DIG-frames-10/`. Exact wrapped argv (one argument per line):

```text
env
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
-j1
-M7000
-DElab.async=false
-o
/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs/AspisDigFrames.olean
/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean
```

`#print axioms` output (FAILED elaboration; not accepted):

```text
'AspisRefine.Transcript.byte_roundtrip' depends on axioms: [propext]
'AspisRefine.Transcript.bytesOf_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.tagged_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.u32_bytes' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.lengthBytes_mod32' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_frame' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_refines' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.block_refines' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.resume_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### DIG-frames-11

Target: `/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean`. Source SHA-256: `41599fdca4cff744811c1dc42746a9e6a8f6ce3d60046cc707679bf669838329`.

Receipt: `W/receipts/DIG-frames-11/`. Exact wrapped argv (one argument per line):

```text
env
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
-j1
-M7000
-DElab.async=false
-o
/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs/AspisDigFrames.olean
/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean
```

`#print axioms` output (FAILED elaboration; not accepted):

```text
'AspisRefine.Transcript.byte_roundtrip' depends on axioms: [propext]
'AspisRefine.Transcript.bytesOf_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.tagged_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.u32_bytes' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.lengthBytes_mod32' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_frame' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_refines' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.block_refines' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.resume_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### DIG-frames-12

Target: `/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean`. Source SHA-256: `1db08d76f5f55cb2cc06c68cfa80f24197462b0d4e33a85206acfbb7f0667a40`.

Receipt: `W/receipts/DIG-frames-12/`. Exact wrapped argv (one argument per line):

```text
env
LEAN_PATH=/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs:/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
-j1
-M7000
-DElab.async=false
-o
/home/dombarker/project-offloads/future-version-20261111/p0/dig/objs/AspisDigFrames.olean
/home/dombarker/project-offloads/future-version-20261111/p0/dig/src/AspisDigFrames.lean
```

`#print axioms` output:

```text
'AspisRefine.Transcript.byte_roundtrip' depends on axioms: [propext]
'AspisRefine.Transcript.bytesOf_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.tagged_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.u32_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.lengthBytes_mod32' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.absorb_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.block_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.start_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.Transcript.resume_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
```


## Round 2

16 November 2026. Base: round-1 `173ad5c73a7`; merged `origin/future-version`
in the single requested merge operation, producing `ada2ac508d6` (contains
`b9fcf7769bb`). Only new lane Lean files and this lane's records were added
after that merge. No emitted Lean, Rust, Aeneas library or model was edited.

### Outcome and limits

1. **Runtime contract and deployed transport established, conditionally.**
   `contracts/RuntimeSha256Value_digest.lean` defines the requested root name
   `AspisContracts.RuntimeSha256Value.digest H`, resolving `hashv` and
   `Hash.to_bytes` unqualified inside `namespace AspisX1`. The contract is
   exactly their sequential Result composition returning the ideal ordered
   flattened input's reply. It is a Prop-valued def, not an axiom. The
   contract implies both deployed digest methods, for every input and old
   buffer, and equality of the whole deployed Digest32 instance with `dig H`.
   All four accepted byte transcript refinements transfer. Resume needs no
   runtime hypothesis. The new scalar, queries and semantic-block instance
   transports and a generic DigCode transport are also proved.
   The round-1 `SolanaDigestRealises` remains as a compatibility definition in
   an unchanged round-1 file; `runtime_contract_iff_legacy` proves equivalence.
   All new runtime consumers use the convention's new name.

2. **The proposed ordered-trace adequacy obligation is false, even on successful
   ideal runs.** For ANY Parts `ps`, `once ps` calls it once and discards the
   reply; `twice ps` calls the EXACT SAME parts twice and discards both replies.
   `once_twice_run` proves equality for EVERY Digest32 Unit instance, including
   all selected-input failures and divergence. `once_twice_success` proves
   both runs succeed for EVERY H. `once_twice_trace_ne` proves their ordered
   traces differ (length one versus two). Aeneas Result's `vis` case adds no
   counterexample loophole: its only effect is failure, with PEmpty output;
   the proof covers that case too. Thus the successful-run restriction does
   not rescue ordered trace equality. This is a genuine counterexample on
   the requested carrier and domain, not a weakened success criterion.

   The strongest adequacy result established HERE is exact query MEMBERSHIP
   on successful ideal runs. `probe_run` constructs an ordinary trait instance
   failing on one selected flattened input. Under success of either original
   run, universal instance equality implies that each input belongs to both
   traces or neither (`trace_membership_adequacy`). `source_query_membership`
   applies this to any two universally correct reifications of the same emitted
   function. This is not a claim that membership is a maximal possible semantic
   invariant; it specifically does not establish order or multiplicities.
   No unique ordered `emittedTrace` is defined. The ordered concrete trace
   results below remain properties of the inspected call syntax. They must
   not be advertised as intrinsic traces recovered from the source equations.

   Required next interface for full ordered provenance: an operational,
   call-site-preserving simulation/certificate checked against the emitted
   bind structure. The current stateless extensional Digest32 equations cannot
   supply that evidence. Neither emission nor model was changed to hide this.

3. **Sampling is advanced but NOT completed.** The field lane is merged.
   `scalar_source` / `scalar_k_source` are universal source equations, with
   exact three-input ordered reified traces and source states. Their entire
   Result behavior is retained, including fail/div from the emitted sampler.
   `queries_source` checks a bind-by-bind reification of the pinned function,
   `queries_eq_chain` simplifies its finite array setup to the seventeen-call
   spine, and `queries_byte_behavior` proves the absorb plus eight ordered
   squeeze/advance pairs and exact final emitted pure continuation. All eight
   pairs are eager even if the scanner later returns a clean error; this agrees
   with the existing `R1QuerySampler` / `R1QuerySamplerBridge` eager chain shape.
   No early-stop Q22SamplerProgram was substituted for that eager model chain.

   `AspisDigSamplerDecode.lean` proves total canonicalisation for every u32
   limb, preservation under absQM31/absE, total decode8, and equality to the
   EXISTING model `SamplerFieldDecode.decode4` in both wide coordinates.
   `qm31_abstract_decode` and `ordinary_abstract_decode` expose the remaining
   emitted digit computations without assuming their correctness. These are
   field-decoder/local source-helper results, NOT the full model sampler
   refinements. In particular no new hypothesis packages the rank theorem.

   `SemanticTranscript.sample_block_behavior` is a whole-domain case split:
   wrong row returns the exact RowOrder error and unchanged state with no calls;
   matching row has exactly the model raw absorb, squeeze and advance, with
   state equality. It uses the framed slice AS GIVEN. Both wrapping additions
   are exact/no-wrap under row < 96. Outside that bounded caller domain it
   states the emitted modular next-row update exactly. The public statement
   constructs the input state, adding no state-correspondence premise.

   STILL OWED: emitted qm31_div_pass/qm31_digits and low_base_p_digits versus
   positional blockRank/base-P digits, gamma carry/modulus P^8-1 and its no-wrap
   bounds, QueryScan/query_words/queries_from_pairs versus the mathematical
   bounded distinct-word scanner (success and clean exhaustion), and circle
   sampler/validated circle output refinement. No counterexample to these
   arithmetic obligations was found. They are unfinished proof work, not a new
   trust assumption and not an environment blocker. Consequently full task 3,
   Phase 1 item 4, and the lane's source-to-model sampler target remain open.

### Hypotheses and domain audit

- `AspisContracts.RuntimeSha256Value.digest H`: the expressly permitted runtime
  trust-row hypothesis. As in round 1, use H equal to the model SHA-256 oracle
  when instantiating the real runtime row; no arbitrary-H realisation is claimed.
  Runtime row text: ordered request slices' reply is SHA-256, with the pinned
  write-boundary/fidelity conditions. The composed contract covers the SDK hash
  extraction as directed by the round-2 binding ruling.
- `row.val < 96`: retained named caller obligation for absorb/block and scalar/
  queries byte behavior. No caller schedule is proved. Semantic block records
  both exact modular behavior on ALL rows and no-wrap on the named bounded
  caller domain; its next-row addition is no-wrap because row = next_row there.
- `success`, universal instance equivalence, and `source₁/source₂`: precisely
  the generic adequacy schema requested by the brief, not new concrete runtime
  assumptions. `probe_run` uses the same explicit success premise. The source
  reification equations themselves are proved for ALL instances, not assumed.
- `parts_frame` and `sample_block_behavior_of_state` have the explicit input
  representation equality `self.state = bytesOf s`. This is a local transport
  helper. The final `sample_block_behavior` constructs that input and discharges
  the equality by reflexivity; no such hypothesis remains in that statement.
- `index4/index8` have only their array-index range bounds, and are local source
  helpers. Every fixed index in decode8/qm31 decoder applications is discharged.
- No PlatformWord64, canonical-input, parser, rank-correctness or sampler-
  correctness premise was added. Canonicalisation/decoder theorems are total
  for arbitrary u32 input limbs. Data arguments H, parts and code are universal.
- Partial-operation ruling: no success of the pure sampler is presumed in
  scalar/queries byte behavior. The exact final emitted Result is exposed,
  including its failure, divergence or clean error. The future full sampler
  proof must prove its model-domain results and every remaining branch rather
  than treating these equations as discharging arithmetic or bounded draws.

### Environment and external audit

Read the entire round-1 record and `/Users/dominic/ZK/AGENTS.md`, including
security sections 1–8; revisited trust rows, maps, plan sections 2.0/2.3/3/4 and
relevant S1 wrapping worklist sites. `bash W/p0/env/check_env.sh` passed at the
start: all four pinned Funs/Types source hashes matched the supplied hashes.
Verifier-only LEAN_PATH was used. The merged AspisAbsField was compiled into
the lane overlay because the lead's base path did not contain that module.
Pinned emission, ported model, Mathlib/Aeneas and round-1 objects were reused
by reference; no object tree or dependencies were rebuilt.

Accepted externals appearing in the SUCCESSFUL round-2 audits:

| External | Map of record / binding ruling |
|---|---|
| `solana_sha256_hasher.hashv` | RuntimeSha256Value |
| `solana_hash.Hash.to_bytes` | SdkTypeModels (HM-A) in the TSV; covered by the composed RuntimeSha256Value value contract per round-2 ruling |
| `solana_hash.Hash` | emitted opaque SDK type, SdkTypeModels (HM-A) |
| `core.array.Array.map` | CoreArraySliceOps (HM-D), reached by query_words |

`core.array.Array.map` occurs in the type/body of the retained emitted query
continuation. No behavior of it was used: the same opaque computation remains
on both sides. A future query-word refinement must introduce its exact named
contract or discharge that library operation. Every other successful audit
uses only propext, Classical.choice and Quot.sound. No new axioms, sorry/admit,
native_decide or ofReduceBool occur in lane sources. Error-recovery sorryAx in
FAILED attempt outputs is retained as failure evidence, never as validation.

### Compilation and resource evidence

Every launch checked `W/p0/HOLD` immediately before calling fv_slot.sh; it was
clear for every launched round-2 compile. All jobs were sequential, capped at
8 GiB/no swap, with `lean -j1 -M7000 -DElab.async=false`, a fresh attempt name,
and a 120-second timeout. All writes were under W/p0/dig. Sources were written
to `.new` and renamed; replaced sources were moved into quarantine. No memory
kill, cap increase, package replay, certificate build or unchanged full
regression occurred. Queries' straight-line syntax has 17 call binds and finite
8-element array setup; its elaboration uses maxRecDepth 2048, not kernel
normalisation of a large recurrence. All failures were elaboration/syntax/
local simplification issues; no failure was retried unchanged with a higher
resource cap. Failed sources and receipts are retained.

Exact source hashes, source revisions, target paths, wrapped commands, expanded
argv, exit, wall time, peak RSS, swaps, cgroup peak/limits/admission, and complete
#print axioms/error logs for EVERY launched attempt are in
[P0-DIG-R2-COMPILES.json](P0-DIG-R2-COMPILES.json).
The source revision for the overlay is merge `ada2ac508d6` plus its per-attempt
source SHA-256; the final commit records the same validated source content.
Each host receipt is W/receipts/<attempt>/. Failed attempts are not validation.
Final host lane footprint: 7.9 MiB. No wallet keys or accounts were created,
changed, refunded or removed.

| Attempt | Target | Exit | Wall | Peak RSS KiB | Swaps | Cgroup peak bytes |
|---|---|---:|---|---:|---:|---:|
| DIG2-contract-1 | RuntimeSha256Value_digest.lean | 0 | 0:01.04 | 2715672 | 0 | 258772992 |
| DIG2-runtime-1 | AspisDigRuntime.lean | 0 | 0:01.83 | 4146076 | 0 | 351973376 |
| DIG2-adequacy-1 | AspisDigAdequacy.lean | 1 | 0:01.54 | 2700932 | 0 | 235749376 |
| DIG2-adequacy-2 | AspisDigAdequacy.lean | 0 | 0:01.58 | 2718500 | 0 | 254668800 |
| DIG2-sampling-source-1 | AspisDigSamplingSource.lean | 1 | 0:00.45 | 1360212 | 0 | 159838208 |
| DIG2-abs-import-1 | AspisAbsField.lean | 0 | 0:01.44 | 2966760 | 0 | 284614656 |
| DIG2-sampling-source-2 | AspisDigSamplingSource.lean | 1 | 0:01.74 | 4156200 | 0 | 352141312 |
| DIG2-sampling-source-3 | AspisDigSamplingSource.lean | 0 | 0:01.66 | 4170000 | 0 | 366473216 |
| DIG2-semantic-1 | AspisDigSemantic.lean | 1 | 0:01.63 | 4151004 | 0 | 352239616 |
| DIG2-semantic-2 | AspisDigSemantic.lean | 1 | 0:01.80 | 4150684 | 0 | 352067584 |
| DIG2-semantic-3 | AspisDigSemantic.lean | 0 | 0:01.69 | 4165492 | 0 | 366870528 |
| DIG2-queries-source-1 | AspisDigQueriesSource.lean | 1 | 0:03.24 | 4245292 | 0 | 447758336 |
| DIG2-queries-source-2 | AspisDigQueriesSource.lean | 1 | 0:04.44 | 4254736 | 0 | 456593408 |
| DIG2-queries-source-3 | AspisDigQueriesSource.lean | 1 | 0:05.78 | 4272224 | 0 | 478482432 |
| DIG2-queries-source-4 | AspisDigQueriesSource.lean | 1 | 0:08.09 | 4271420 | 0 | 472924160 |
| DIG2-queries-source-5 | AspisDigQueriesSource.lean | 0 | 0:05.72 | 4277688 | 0 | 482799616 |
| DIG2-queries-chain-1 | AspisDigQueriesSource.lean | 1 | 0:08.46 | 4383772 | 0 | 591736832 |
| DIG2-queries-chain-2 | AspisDigQueriesSource.lean | 0 | 0:08.38 | 4398536 | 0 | 612913152 |
| DIG2-sampler-decode-1 | AspisDigSamplerDecode.lean | 1 | 0:02.01 | 3099196 | 0 | 283209728 |
| DIG2-sampler-decode-2 | AspisDigSamplerDecode.lean | 1 | 0:01.51 | 3098392 | 0 | 286851072 |
| DIG2-sampler-decode-3 | AspisDigSamplerDecode.lean | 0 | 0:01.38 | 3108768 | 0 | 293306368 |
| DIG2-queries-behavior-1 | AspisDigQueriesSource.lean | 0 | 0:08.92 | 4376488 | 0 | 593223680 |
| DIG2-sampler-decode-4 | AspisDigSamplerDecode.lean | 1 | 0:01.57 | 3100384 | 0 | 285462528 |
| DIG2-semantic-4 | AspisDigSemantic.lean | 1 | 0:01.99 | 4154232 | 0 | 353067008 |
| DIG2-sampler-decode-5 | AspisDigSamplerDecode.lean | 0 | 0:01.63 | 3109192 | 0 | 297324544 |
| DIG2-semantic-5 | AspisDigSemantic.lean | 1 | 0:02.18 | 4150248 | 0 | 350187520 |
| DIG2-sampler-decode-6 | AspisDigSamplerDecode.lean | 1 | 0:01.75 | 3099384 | 0 | 284639232 |
| DIG2-sampler-decode-7 | AspisDigSamplerDecode.lean | 1 | 0:01.64 | 3102248 | 0 | 286953472 |
| DIG2-sampler-decode-8 | AspisDigSamplerDecode.lean | 1 | 0:01.73 | 3102572 | 0 | 289251328 |
| DIG2-sampler-decode-9 | AspisDigSamplerDecode.lean | 0 | 0:01.78 | 3112244 | 0 | 297385984 |
| DIG2-semantic-6 | AspisDigSemantic.lean | 0 | 0:02.22 | 4164900 | 0 | 366252032 |
| DIG2-join-1 | AspisDigRound2.lean | 0 | 0:01.84 | 4153724 | 0 | 357744640 |

The final focused dependency join is AspisDigRound2.lean, DIG2-join-1; this
imports the final modules and audits its deployed-instance transport theorems.
It is a focused integration check against cached dependencies, not a coherent
release replay or full verifier/security proof. Successful per-module audits
are in the JSON with the exact source hashes. Nothing about runtime conformance
is inferred from compilation. Runtime/Rust/reproducible-build suites were not
run because no covered Rust/artifact changed.

### Exact round-2 theorem statements

The headers below are copied from the final sources. Namespace/import context,
abbreviations and definitions are in the linked files; `α : Type` is the
implicit universal variable in DigCode's generic lemmas where present. The
runtime contract's definition is included first. Every public theorem has a
#print axioms in its source. The private ofResult_ok is a tiny normalisation
helper whose proof is included in the audited queries_eq_chain closure.


#### contracts/RuntimeSha256Value_digest.lean

Source SHA-256: `965b8c1766cf6c6110295c576914af9cecf801406fa6e561b6cd168d21b60db8`.

The named RuntimeSha256Value contract hypothesis, uninstantiated:

```lean
def _root_.AspisContracts.RuntimeSha256Value.digest (H : Oracle) : Prop :=
  ∀ (parts : Parts),
    (do let h ← solana_sha256_hasher.hashv parts
        solana_hash.Hash.to_bytes h) = .ok (bytesOf (H (flatten parts)))
```

#### AspisDigRuntime.lean

Source SHA-256: `c0fde4621b6eed8c973748303937b67ccaef7e960cfcaebb8e1ab87308b56041`.

`solana_digest_eq` — [AspisDigRuntime.lean:11](../lean/refine/AspisDigRuntime.lean#L11).

Conditional deployed source-to-ideal transport; ordered traces remain reified. No runtime contract is discharged and no whole-verifier theorem is claimed.

```lean
theorem solana_digest_eq (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (self : SolanaDigest) (parts : Parts) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32.digest self parts =
      (dig H).digest () parts
```

`solana_digest_into_eq` — [AspisDigRuntime.lean:17](../lean/refine/AspisDigRuntime.lean#L17).

Conditional deployed source-to-ideal transport; ordered traces remain reified. No runtime contract is discharged and no whole-verifier theorem is claimed.

```lean
theorem solana_digest_into_eq (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (self : SolanaDigest) (parts : Parts) (old : DigestBytes) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into self parts old =
      (dig H).digest_into () parts old
```

`solana_instance_eq` — [AspisDigRuntime.lean:23](../lean/refine/AspisDigRuntime.lean#L23).

Conditional deployed source-to-ideal transport; ordered traces remain reified. No runtime contract is discharged and no whole-verifier theorem is claimed.

```lean
theorem solana_instance_eq (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H) :
    SolanaDigest.Insts.Aspis_coreDigestDigest32 = dig H
```

`runtime_contract_iff_legacy` — [AspisDigRuntime.lean:35](../lean/refine/AspisDigRuntime.lean#L35).

Conditional deployed source-to-ideal transport; ordered traces remain reified. No runtime contract is discharged and no whole-verifier theorem is claimed.

```lean
theorem runtime_contract_iff_legacy (H : Oracle) :
    AspisContracts.RuntimeSha256Value.digest H ↔ SolanaDigestRealises H
```

`absorb_deployed_refines` — [AspisDigRuntime.lean:42](../lean/refine/AspisDigRuntime.lean#L42).

Conditional deployed source-to-ideal transport; ordered traces remain reified. No runtime contract is discharged and no whole-verifier theorem is claimed.

```lean
theorem absorb_deployed_refines (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (s : State) (row : U8) (bounded : row.val < 96) (payload : Slice U8) :
    let q := AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)
    aspis_r1_cost_probe.transcript.Transcript.absorb
        SolanaDigest.Insts.Aspis_coreDigestDigest32 ⟨bytesOf s, ()⟩ row payload =
        .ok ⟨bytesOf (H q), ()⟩ ∧
      DigCode.trace H (absorb ⟨bytesOf s, ()⟩ row payload) = [q] ∧
      (U8.wrapping_add 160#u8 row).val = 160 + row.val
```

`block_deployed_refines` — [AspisDigRuntime.lean:55](../lean/refine/AspisDigRuntime.lean#L55).

Conditional deployed source-to-ideal transport; ordered traces remain reified. No runtime contract is discharged and no whole-verifier theorem is claimed.

```lean
theorem block_deployed_refines (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (s : State) (row : U8) (bounded : row.val < 96) (payload : Slice U8) :
    let q := AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)
    let a := H q
    aspis_r1_cost_probe.transcript.Transcript.block
        SolanaDigest.Insts.Aspis_coreDigestDigest32 ⟨bytesOf s, ()⟩ row payload =
        .ok (bytesOf (step H a).1, ⟨bytesOf (step H a).2, ()⟩) ∧
      DigCode.trace H (block ⟨bytesOf s, ()⟩ row payload) =
        [q, squeeze (bytes a), AspisV8R19.DuplexFrames.advance (bytes a)] ∧
      (U8.wrapping_add 160#u8 row).val = 160 + row.val
```

`start_deployed_refines` — [AspisDigRuntime.lean:70](../lean/refine/AspisDigRuntime.lean#L70).

Conditional deployed source-to-ideal transport; ordered traces remain reified. No runtime contract is discharged and no whole-verifier theorem is claimed.

```lean
theorem start_deployed_refines (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (s : State) (variant : Variant) :
    let q := AspisR1.RawTranscriptFrameBytes.reseed (byteOf (variantTag variant)) s
    aspis_r1_cost_probe.transcript.Transcript.new
        SolanaDigest.Insts.Aspis_coreDigestDigest32 () (bytesOf s) variant =
        .ok ⟨bytesOf (H q), ()⟩ ∧
      DigCode.trace H (start (bytesOf s) variant) = [q]
```

`resume_deployed_refines` — [AspisDigRuntime.lean:81](../lean/refine/AspisDigRuntime.lean#L81).

Conditional deployed source-to-ideal transport; ordered traces remain reified. No runtime contract is discharged and no whole-verifier theorem is claimed.

```lean
theorem resume_deployed_refines (H : Oracle) (s : State) :
    aspis_r1_cost_probe.transcript.Transcript.resume
        SolanaDigest.Insts.Aspis_coreDigestDigest32 () (bytesOf s) =
        .ok ⟨bytesOf s, ()⟩ ∧
      DigCode.trace H (resume (bytesOf s)) = []
```


#### AspisDigAdequacy.lean

Source SHA-256: `940b24df1103e59417cd2a2efb394c3aad456182852011d3327de83ab9203726`.

`once_twice_run` — [AspisDigAdequacy.lean:15](../lean/refine/AspisDigAdequacy.lean#L15).

Generic interpreter/adequacy or counterexample result. Establishes only the exact displayed semantic statement, not ordered emitted-trace uniqueness.

```lean
theorem once_twice_run (ps : Parts) (D : aspis_core.digest.Digest32 Unit) :
    run D (once ps) = run D (twice ps)
```

`once_twice_success` — [AspisDigAdequacy.lean:28](../lean/refine/AspisDigAdequacy.lean#L28).

Generic interpreter/adequacy or counterexample result. Establishes only the exact displayed semantic statement, not ordered emitted-trace uniqueness.

```lean
theorem once_twice_success (ps : Parts) (H : Oracle) :
    run (dig H) (once ps) = .ok () ∧ run (dig H) (twice ps) = .ok ()
```

`once_twice_trace_ne` — [AspisDigAdequacy.lean:32](../lean/refine/AspisDigAdequacy.lean#L32).

Generic interpreter/adequacy or counterexample result. Establishes only the exact displayed semantic statement, not ordered emitted-trace uniqueness.

```lean
theorem once_twice_trace_ne (ps : Parts) (H : Oracle) :
    trace H (once ps) ≠ trace H (twice ps)
```

`probe_run` — [AspisDigAdequacy.lean:45](../lean/refine/AspisDigAdequacy.lean#L45).

Generic interpreter/adequacy or counterexample result. Establishes only the exact displayed semantic statement, not ordered emitted-trace uniqueness.

```lean
theorem probe_run (H : Oracle) (q : Bytes) (p : DigCode α) (a : α)
    (success : run (dig H) p = .ok a) :
    run (probe H q) p = if q ∈ trace H p then .fail .panic else .ok a
```

`trace_membership_adequacy` — [AspisDigAdequacy.lean:66](../lean/refine/AspisDigAdequacy.lean#L66).

Generic interpreter/adequacy or counterexample result. Establishes only the exact displayed semantic statement, not ordered emitted-trace uniqueness.

```lean
theorem trace_membership_adequacy (p₁ p₂ : DigCode α)
    (equivalent : ∀ D : aspis_core.digest.Digest32 Unit, run D p₁ = run D p₂)
    (H : Oracle) (a : α) (success : run (dig H) p₁ = .ok a) (q : Bytes) :
    q ∈ trace H p₁ ↔ q ∈ trace H p₂
```

`source_query_membership` — [AspisDigAdequacy.lean:80](../lean/refine/AspisDigAdequacy.lean#L80).

Generic interpreter/adequacy or counterexample result. Establishes only the exact displayed semantic statement, not ordered emitted-trace uniqueness.

```lean
theorem source_query_membership (f : aspis_core.digest.Digest32 Unit → Result α)
    (p₁ p₂ : DigCode α)
    (source₁ : ∀ D, run D p₁ = f D) (source₂ : ∀ D, run D p₂ = f D)
    (H : Oracle) (a : α) (success : f (dig H) = .ok a) (q : Bytes) :
    q ∈ trace H p₁ ↔ q ∈ trace H p₂
```


#### AspisDigSamplingSource.lean

Source SHA-256: `6c6c20eb92de6ca044ab36b90e41403ed331c4f040446dab8d67d90ee2890696`.

`run_ofResult` — [AspisDigSamplingSource.lean:21](../lean/refine/AspisDigSamplingSource.lean#L21).

Local source-helper / byte-layer behavior. The remaining sampler is the emitted computation, not the model rank map; not a completed field sampler refinement.

```lean
theorem run_ofResult (D : aspis_core.digest.Digest32 Unit) (r : Result α) :
    run D (ofResult r) = r
```

`trace_ofResult` — [AspisDigSamplingSource.lean:33](../lean/refine/AspisDigSamplingSource.lean#L33).

Local source-helper / byte-layer behavior. The remaining sampler is the emitted computation, not the model rank map; not a completed field sampler refinement.

```lean
theorem trace_ofResult (H : Oracle) (r : Result α) : trace H (ofResult r) = []
```

`scalar_k_source` — [AspisDigSamplingSource.lean:64](../lean/refine/AspisDigSamplingSource.lean#L64).

Local source-helper / byte-layer behavior. The remaining sampler is the emitted computation, not the model rank map; not a completed field sampler refinement.

```lean
theorem scalar_k_source (D : aspis_core.digest.Digest32 Unit)
    (self : T) (row : U8) (payload : Slice U8) :
    (scalar_k self row payload).run D =
      aspis_r1_cost_probe.transcript.Transcript.scalar_k D self row payload
```

`scalar_source` — [AspisDigSamplingSource.lean:75](../lean/refine/AspisDigSamplingSource.lean#L75).

Local source-helper / byte-layer behavior. The remaining sampler is the emitted computation, not the model rank map; not a completed field sampler refinement.

```lean
theorem scalar_source (D : aspis_core.digest.Digest32 Unit)
    (self : T) (row : U8) (payload : Slice U8) (nonzero : Bool) :
    (scalar self row payload nonzero).run D =
      aspis_r1_cost_probe.transcript.Transcript.scalar D self row payload nonzero
```

`scalar_k_byte_behavior` — [AspisDigSamplingSource.lean:88](../lean/refine/AspisDigSamplingSource.lean#L88).

Local source-helper / byte-layer behavior. The remaining sampler is the emitted computation, not the model rank map; not a completed field sampler refinement.

```lean
theorem scalar_k_byte_behavior (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) :
    let q := AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)
    let a := H q
    let p := (bytesOf (step H a).1, (⟨bytesOf (step H a).2, ()⟩ : T))
    aspis_r1_cost_probe.transcript.Transcript.scalar_k (dig H) ⟨bytesOf s, ()⟩ row payload =
        scalarKFinish p row ∧
      DigCode.trace H (scalar_k ⟨bytesOf s, ()⟩ row payload) =
        [q, squeeze (bytes a), AspisV8R19.DuplexFrames.advance (bytes a)]
```

`scalar_byte_behavior` — [AspisDigSamplingSource.lean:108](../lean/refine/AspisDigSamplingSource.lean#L108).

Local source-helper / byte-layer behavior. The remaining sampler is the emitted computation, not the model rank map; not a completed field sampler refinement.

```lean
theorem scalar_byte_behavior (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) (nonzero : Bool) :
    let q := AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)
    let a := H q
    let p := (bytesOf (step H a).1, (⟨bytesOf (step H a).2, ()⟩ : T))
    aspis_r1_cost_probe.transcript.Transcript.scalar (dig H) ⟨bytesOf s, ()⟩ row payload nonzero =
        scalarFinish p row nonzero ∧
      DigCode.trace H (scalar ⟨bytesOf s, ()⟩ row payload nonzero) =
        [q, squeeze (bytes a), AspisV8R19.DuplexFrames.advance (bytes a)]
```


#### AspisDigQueriesSource.lean

Source SHA-256: `6f6c09706a8bd80f81858cbd340f4ebded38ce296af9f589f347918771f3e240`.

`queries_source` — [AspisDigQueriesSource.lean:247](../lean/refine/AspisDigQueriesSource.lean#L247).

Local source-helper / seventeen-call byte spine. The pure bounded scanner remains emitted and its model output/error refinement is not claimed.

```lean
theorem queries_source (D : aspis_core.digest.Digest32 Unit)
    (self : T) (row : U8) (payload : Slice U8) :
    (queries self row payload).run D =
      aspis_r1_cost_probe.transcript.Transcript.queries D self row payload
```

`ofResult_ok` — [AspisDigQueriesSource.lean:281](../lean/refine/AspisDigQueriesSource.lean#L281).

Local source-helper / seventeen-call byte spine. The pure bounded scanner remains emitted and its model output/error refinement is not claimed.

```lean
private theorem ofResult_ok {α : Type} (a : α) :
    DigCode.ofResult (.ok a) = .done a
```

`queries_eq_chain` — [AspisDigQueriesSource.lean:284](../lean/refine/AspisDigQueriesSource.lean#L284).

Local source-helper / seventeen-call byte spine. The pure bounded scanner remains emitted and its model output/error refinement is not claimed.

```lean
theorem queries_eq_chain (self : T) (row : U8) (payload : Slice U8) :
    queries self row payload = queriesChain self row payload
```

`queries_byte_behavior` — [AspisDigQueriesSource.lean:302](../lean/refine/AspisDigQueriesSource.lean#L302).

Local source-helper / seventeen-call byte spine. The pure bounded scanner remains emitted and its model output/error refinement is not claimed.

```lean
theorem queries_byte_behavior (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) :
    let q := AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf)
    let a := H q
    let st := queryStates H a
    let bs := Array.make 8#usize [
      bytesOf (step H (st 0)).1, bytesOf (step H (st 1)).1,
      bytesOf (step H (st 2)).1, bytesOf (step H (st 3)).1,
      bytesOf (step H (st 4)).1, bytesOf (step H (st 5)).1,
      bytesOf (step H (st 6)).1, bytesOf (step H (st 7)).1]
    let xs := Array.make 8#usize [
      bytesOf (st 1), bytesOf (st 2), bytesOf (st 3), bytesOf (st 4),
      bytesOf (st 5), bytesOf (st 6), bytesOf (st 7), bytesOf (st 8)]
    aspis_r1_cost_probe.transcript.Transcript.queries (dig H) ⟨bytesOf s, ()⟩ row payload =
        queriesFinish ⟨bytesOf a, ()⟩ bs xs ∧
      DigCode.trace H (queries ⟨bytesOf s, ()⟩ row payload) = q :: queryInputs H 8 a ∧
      (U8.wrapping_add 160#u8 row).val = 160 + row.val
```


#### AspisDigSamplerDecode.lean

Source SHA-256: `436cb24158ade14900888c71c97dd8a275c474be50ce12e003186e338f9d865c`.

`rem_P` — [AspisDigSamplerDecode.lean:16](../lean/refine/AspisDigSamplerDecode.lean#L16).

Field canonicalisation/decoder refinement or local indexing helper. The digit rank loops remain emitted; does not prove the full sampler positional-rank correspondence.

```lean
theorem rem_P (x : U32) : (x % aspis_core.field.P : Result U32) = .ok (modP x)
```

`modP_val` — [AspisDigSamplerDecode.lean:20](../lean/refine/AspisDigSamplerDecode.lean#L20).

Field canonicalisation/decoder refinement or local indexing helper. The digit rank loops remain emitted; does not prove the full sampler positional-rank correspondence.

```lean
theorem modP_val (x : U32) : (modP x).val = x.val % P
```

`modP_canon` — [AspisDigSamplerDecode.lean:27](../lean/refine/AspisDigSamplerDecode.lean#L27).

Field canonicalisation/decoder refinement or local indexing helper. The digit rank loops remain emitted; does not prove the full sampler positional-rank correspondence.

```lean
theorem modP_canon (x : U32) : CanonM31 (modP x)
```

`abs_modP` — [AspisDigSamplerDecode.lean:32](../lean/refine/AspisDigSamplerDecode.lean#L32).

Field canonicalisation/decoder refinement or local indexing helper. The digit rank loops remain emitted; does not prove the full sampler positional-rank correspondence.

```lean
theorem abs_modP (x : U32) : absM31 (modP x) = absM31 x
```

`canonical_qm31_total` — [AspisDigSamplerDecode.lean:36](../lean/refine/AspisDigSamplerDecode.lean#L36).

Field canonicalisation/decoder refinement or local indexing helper. The digit rank loops remain emitted; does not prove the full sampler positional-rank correspondence.

```lean
theorem canonical_qm31_total (x : aspis_core.field.QM31) :
    aspis_core.field.wide_exact.canonical_qm31 x = .ok (canonQ x)
```

`canonQ_canon` — [AspisDigSamplerDecode.lean:42](../lean/refine/AspisDigSamplerDecode.lean#L42).

Field canonicalisation/decoder refinement or local indexing helper. The digit rank loops remain emitted; does not prove the full sampler positional-rank correspondence.

```lean
theorem canonQ_canon (x : aspis_core.field.QM31) : CanonQM31 (canonQ x)
```

`abs_canonQ` — [AspisDigSamplerDecode.lean:45](../lean/refine/AspisDigSamplerDecode.lean#L45).

Field canonicalisation/decoder refinement or local indexing helper. The digit rank loops remain emitted; does not prove the full sampler positional-rank correspondence.

```lean
theorem abs_canonQ (x : aspis_core.field.QM31) : absQM31 (canonQ x) = absQM31 x
```

`from_qm31_total` — [AspisDigSamplerDecode.lean:48](../lean/refine/AspisDigSamplerDecode.lean#L48).

Field canonicalisation/decoder refinement or local indexing helper. The digit rank loops remain emitted; does not prove the full sampler positional-rank correspondence.

```lean
theorem from_qm31_total (x : aspis_core.field.QM31) :
    aspis_core.field.wide_exact.WideExact.from_qm31 x =
      .ok ⟨canonQ x, aspis_core.field.QM31.ZERO⟩
```

`wide_new_total` — [AspisDigSamplerDecode.lean:53](../lean/refine/AspisDigSamplerDecode.lean#L53).

Field canonicalisation/decoder refinement or local indexing helper. The digit rank loops remain emitted; does not prove the full sampler positional-rank correspondence.

```lean
theorem wide_new_total (x y : aspis_core.field.QM31) :
    aspis_core.field.wide_exact.WideExact.new x y = .ok ⟨canonQ x, canonQ y⟩
```

`abs_wide_new` — [AspisDigSamplerDecode.lean:58](../lean/refine/AspisDigSamplerDecode.lean#L58).

Field canonicalisation/decoder refinement or local indexing helper. The digit rank loops remain emitted; does not prove the full sampler positional-rank correspondence.

```lean
theorem abs_wide_new (x y : aspis_core.field.QM31) :
    absE ⟨canonQ x, canonQ y⟩ = (⟨absQM31 x, absQM31 y⟩ : AspisWideTower.WideExact)
```

`index8` — [AspisDigSamplerDecode.lean:67](../lean/refine/AspisDigSamplerDecode.lean#L67).

Field canonicalisation/decoder refinement or local indexing helper. The digit rank loops remain emitted; does not prove the full sampler positional-rank correspondence.

```lean
theorem index8 (ds : Digits) (i : Usize) (hi : i.val < 8) :
    Array.index_usize ds i = .ok (limb ds ⟨i.val, hi⟩)
```

`decode8_total` — [AspisDigSamplerDecode.lean:77](../lean/refine/AspisDigSamplerDecode.lean#L77).

Field canonicalisation/decoder refinement or local indexing helper. The digit rank loops remain emitted; does not prove the full sampler positional-rank correspondence.

```lean
theorem decode8_total (ds : Digits) :
    aspis_r1_cost_probe.sampler.decode8 ds = .ok ⟨canonQ (lowQ ds), canonQ (highQ ds)⟩
```

`decode8_abs` — [AspisDigSamplerDecode.lean:84](../lean/refine/AspisDigSamplerDecode.lean#L84).

Field canonicalisation/decoder refinement or local indexing helper. The digit rank loops remain emitted; does not prove the full sampler positional-rank correspondence.

```lean
theorem decode8_abs (ds : Digits) :
    absE ⟨canonQ (lowQ ds), canonQ (highQ ds)⟩ =
      (⟨decode4 (limb ds 0).val (limb ds 1).val (limb ds 2).val (limb ds 3).val,
         decode4 (limb ds 4).val (limb ds 5).val (limb ds 6).val (limb ds 7).val⟩ :
       AspisWideTower.WideExact)
```

`index4` — [AspisDigSamplerDecode.lean:97](../lean/refine/AspisDigSamplerDecode.lean#L97).

Field canonicalisation/decoder refinement or local indexing helper. The digit rank loops remain emitted; does not prove the full sampler positional-rank correspondence.

```lean
theorem index4 (ds : Aeneas.Std.Array U32 4#usize) (i : Usize) (hi : i.val < 4) :
    Array.index_usize ds i = .ok (limb4 ds ⟨i.val, hi⟩)
```

`qm31_abstract_decode` — [AspisDigSamplerDecode.lean:104](../lean/refine/AspisDigSamplerDecode.lean#L104).

Field canonicalisation/decoder refinement or local indexing helper. The digit rank loops remain emitted; does not prove the full sampler positional-rank correspondence.

```lean
theorem qm31_abstract_decode (block : Aeneas.Std.Array U8 32#usize) :
    (do let q ← aspis_r1_cost_probe.sampler.qm31_sample block
        Result.ok (absQM31 q)) =
      (do let ds ← aspis_r1_cost_probe.sampler.qm31_digits block
          Result.ok (decode4 (limb4 ds 0).val (limb4 ds 1).val
            (limb4 ds 2).val (limb4 ds 3).val))
```

`ordinary_abstract_decode` — [AspisDigSamplerDecode.lean:117](../lean/refine/AspisDigSamplerDecode.lean#L117).

Field canonicalisation/decoder refinement or local indexing helper. The digit rank loops remain emitted; does not prove the full sampler positional-rank correspondence.

```lean
theorem ordinary_abstract_decode (block : Aeneas.Std.Array U8 32#usize) :
    (do let q ← aspis_r1_cost_probe.sampler.ordinary_sample block
        Result.ok (absE q)) =
      (do let (ds, _) ← aspis_r1_cost_probe.sampler.low_base_p_digits block
          Result.ok (⟨decode4 (limb ds 0).val (limb ds 1).val (limb ds 2).val (limb ds 3).val,
            decode4 (limb ds 4).val (limb ds 5).val (limb ds 6).val (limb ds 7).val⟩ :
            AspisWideTower.WideExact))
```


#### AspisDigSemantic.lean

Source SHA-256: `0af7ce9b6928b5390cdf490a5755ac7f2a6a5d9eb4e6d66c1dde972049b781cb`.

`sample_block_source` — [AspisDigSemantic.lean:28](../lean/refine/AspisDigSemantic.lean#L28).

Exact raw framed semantic-block transition/rejection or its local frame/source helper. Does not prove record parsing, caller row schedule, semantic field sampling or circle outputs.

```lean
theorem sample_block_source (D : aspis_core.digest.Digest32 Unit)
    (self : T) (row : U8) (framed : Slice U8) :
    (sample_block_validated self row framed).run D =
      aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated D self row framed
```

`parts_frame` — [AspisDigSemantic.lean:38](../lean/refine/AspisDigSemantic.lean#L38).

Exact raw framed semantic-block transition/rejection or its local frame/source helper. Does not prove record parsing, caller row schedule, semantic field sampling or circle outputs.

```lean
theorem parts_frame (s : State) (self : T) (hs : self.state = bytesOf s)
    (row : U8) (framed : Slice U8) :
    flatten (parts self row framed) =
      AspisR1.RawTranscriptFrameBytes.absorb s row.val (framed.val.map byteOf)
```

`sample_block_behavior_of_state` — [AspisDigSemantic.lean:53](../lean/refine/AspisDigSemantic.lean#L53).

Exact raw framed semantic-block transition/rejection or its local frame/source helper. Does not prove record parsing, caller row schedule, semantic field sampling or circle outputs.

```lean
theorem sample_block_behavior_of_state (H : Oracle) (s : State) (self : T)
    (hs : self.state = bytesOf s) (row : U8) (framed : Slice U8) :
    if row = self.next_row then
      let q := AspisR1.RawTranscriptFrameBytes.absorb s row.val (framed.val.map byteOf)
      let a := H q
      aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated (dig H) self row framed =
          .ok (.Ok (bytesOf (step H a).1),
            {self with state := bytesOf (step H a).2, next_row := U8.wrapping_add self.next_row 1#u8}) ∧
        DigCode.trace H (sample_block_validated self row framed) =
          [q, squeeze (bytes a), AspisV8R19.DuplexFrames.advance (bytes a)] ∧
        (row.val < 96 → (U8.wrapping_add 160#u8 row).val = 160 + row.val ∧
          (U8.wrapping_add self.next_row 1#u8).val = row.val + 1)
    else
      aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated (dig H) self row framed =
          .ok (.Err (.RowOrder self.next_row row), self) ∧
        DigCode.trace H (sample_block_validated self row framed) = []
```

`sample_block_behavior` — [AspisDigSemantic.lean:90](../lean/refine/AspisDigSemantic.lean#L90).

Exact raw framed semantic-block transition/rejection or its local frame/source helper. Does not prove record parsing, caller row schedule, semantic field sampling or circle outputs.

```lean
theorem sample_block_behavior (H : Oracle) (s : State) (next_row : U8)
    (row : U8) (framed : Slice U8) :
    let self : T
```


#### AspisDigRound2.lean

Source SHA-256: `3a46b4288b09f5e6d33de524d381cdbdbc2dbcdb167afc1789a6475be88dffdb`.

`run_deployed_eq` — [AspisDigRound2.lean:16](../lean/refine/AspisDigRound2.lean#L16).

Conditional deployed source-to-ideal transport at every input. Not a model rank/refinement or full verifier acceptance theorem.

```lean
theorem run_deployed_eq {α : Type} (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H) (p : DigCode α) :
    p.run SolanaDigest.Insts.Aspis_coreDigestDigest32 = p.run (dig H)
```

`scalar_k_deployed_eq` — [AspisDigRound2.lean:21](../lean/refine/AspisDigRound2.lean#L21).

Conditional deployed source-to-ideal transport at every input. Not a model rank/refinement or full verifier acceptance theorem.

```lean
theorem scalar_k_deployed_eq (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (self : Transcript.T) (row : U8) (payload : Slice U8) :
    aspis_r1_cost_probe.transcript.Transcript.scalar_k
        SolanaDigest.Insts.Aspis_coreDigestDigest32 self row payload =
      aspis_r1_cost_probe.transcript.Transcript.scalar_k (dig H) self row payload
```

`scalar_deployed_eq` — [AspisDigRound2.lean:29](../lean/refine/AspisDigRound2.lean#L29).

Conditional deployed source-to-ideal transport at every input. Not a model rank/refinement or full verifier acceptance theorem.

```lean
theorem scalar_deployed_eq (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (self : Transcript.T) (row : U8) (payload : Slice U8) (nonzero : Bool) :
    aspis_r1_cost_probe.transcript.Transcript.scalar
        SolanaDigest.Insts.Aspis_coreDigestDigest32 self row payload nonzero =
      aspis_r1_cost_probe.transcript.Transcript.scalar (dig H) self row payload nonzero
```

`queries_deployed_eq` — [AspisDigRound2.lean:37](../lean/refine/AspisDigRound2.lean#L37).

Conditional deployed source-to-ideal transport at every input. Not a model rank/refinement or full verifier acceptance theorem.

```lean
theorem queries_deployed_eq (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (self : Transcript.T) (row : U8) (payload : Slice U8) :
    aspis_r1_cost_probe.transcript.Transcript.queries
        SolanaDigest.Insts.Aspis_coreDigestDigest32 self row payload =
      aspis_r1_cost_probe.transcript.Transcript.queries (dig H) self row payload
```

`semantic_block_deployed_eq` — [AspisDigRound2.lean:45](../lean/refine/AspisDigRound2.lean#L45).

Conditional deployed source-to-ideal transport at every input. Not a model rank/refinement or full verifier acceptance theorem.

```lean
theorem semantic_block_deployed_eq (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (self : SemanticTranscript.T) (row : U8) (framed : Slice U8) :
    aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated
        SolanaDigest.Insts.Aspis_coreDigestDigest32 self row framed =
      aspis_r1_cost_probe.r1_wire.SemanticTranscript.sample_block_validated
        (dig H) self row framed
```


### Round-2 handoff

Established: the named runtime value contract and conditional deployed digest/
buffer/instance equality; transfers of all four byte methods; an explicit
successful-run counterexample to ordered trace adequacy; successful-run input
membership adequacy; scalar/queries exact source/byte behavior; total field
decoder/canonicalisation correspondence; and semantic framed-block behavior
including wrong-row rejection and named no-wrap bounds.

Retained assumptions: the named runtime contract and bounded-row caller
obligation. Generic adequacy schemas have their explicitly displayed success
and universal-source-equality premises. No sampler-rank fact was assumed.
Validation: capped focused module compiles and final focused dependency join,
with all successful axioms audits; cached pinned dependencies reused.

Remaining blocker: extensional stateless instance equality cannot recover
ordered calls/multiplicities. Separately, full sampler arithmetic and bounded
query-scanner refinement are unfinished, with no external environment blocker.
Next concrete deliverable: a symbolic long-division invariant for the emitted
qm31_div_pass (eight u32 words), including the remainder-shift and narrowing
no-wrap facts, then qm31_digits versus blockRank modulo P^4. Reuse the existing
field decoder bridge. Continue with low_base_p_digits/gamma and QueryScan.
Do not replace this work by a sampler-correctness hypothesis or promote the
inspected traces to emittedTrace uniqueness. Status: target not yet established.


## Round 3

16 November 2026. Base and source revision: `9484482b523c40bc53d5aa513b180215cd199cf3`.
The new files below are the round-3 overlay. No model, emitted source, Rust,
Aeneas library, wallet or key was changed. Read `/Users/dominic/ZK/AGENTS.md`
completely and reused the pinned verifier-only environment. At the start,
`bash W/p0/env/check_env.sh` passed all four supplied source SHA-256 checks.
`W = /home/dombarker/project-offloads/future-version-20261111` throughout.

### Binding interface and outcome

The lead's research `839047d2afe` pointwise-value ruling supersedes the earlier
ordered-trace requirement. No new trace theorem or trace-adequacy work was done.
Round-2 trace results are retained only as recorded material for S3 call bounds.
The separate Phase 3 top-join transport is not claimed here.

**The first deliverable is established:** the pinned emitted `qm31_div_pass`
returns success for EVERY eight-u32 input; its output's little-endian positional
rank is the input rank divided by P, and its returned residue is the input rank
modulo P, strictly below P. `AspisRefine.qm31_div_pass_value` is the direct Result
value equality after numeric abstraction. It is a complete refinement of this
SOURCE HELPER to natural-number division, not the full qm31 sampler/model bridge.
The proof is symbolic induction on the number of remaining limbs. No concrete
256-bit recurrence was unfolded. The array recursion is tied to the actual
pinned loop with `loop_eq_pass`, and `pass_rank` proves the array invariant.

S1 `verifier:9551` decrement and `verifier:9552` remainder shift are discharged
from `j > 0` and remainder < P. The OR operation is proved to concatenate the
low limb exactly, both division and modulo have a nonzero divisor, quotient
narrowing is exact, and final residue narrowing is exact. These properties
hold without PlatformWord64 and without a field-operation hypothesis.
`div_body` is deliberately stronger in a different direction: its exact modular
source equation holds for arbitrary u64 remainder; the arithmetic interpretation
requires the remainder invariant, which the initial zero and every modulo step
establish. No canonicality assumption is placed on the original u32 limbs.

Gamma arithmetic is advanced: the high quotient of a 256-bit rank after eight
divisions is < 257, its increment cannot wrap, and the end-around correction is
exactly `n % (P^8-1) + 1`. `carry_add_exact` discharges S1 `verifier:11538` for ALL
u32 operands. `gamma_increment_exact` discharges the actual operation at S1
`verifier:11701` CONDITIONAL ON the small-quotient bound; connecting that operand
to `floor(blockRank/P^8)` still requires the eight-pass rank loop. The gamma
natural-number lemmas are mathematical/local helper results, NOT refinement of
the emitted carry loop or gamma_sample.

Width-generic `small_increment`, `word_offset`, and `word_byte_offset` give the
arithmetic bounds for S1 9603/9605/9607/9609/9614/9646, 11546,
11611/11613/11615/11617/11622/11654 and the query scanner increments 2925/2937/2938
where their guards/invariants supply the displayed bounds. They do NOT prove
the caller loop invariants or identify the loop's value by themselves.

The new circle deployed transport is universal in its input state and record,
and preserves the entire Result, including aborts and clean errors. It uses
ONLY the named RuntimeSha256Value contract. This is an instance transport, not
a circle source-to-model theorem.

**Round-3 sampling target remains incomplete.** No full `Transcript.scalar`,
`scalar_k`, or `queries` equality to the model's sampled value is claimed. No
counterexample to those obligations has been found. Remaining work is proof
work; the environment is not blocking it. No sampler-correctness assumption was
introduced as a substitute.

### Model counterparts actually used by R33 / Rec40

The following references are to the read-only ported model sources
`W/x6/ported-src`; they name the existing model, not newly invented substitutes:

- `AspisRows40Protocol.lean:34` fixes `p := SelectedTranscriptParams.params`;
  lines 40–53 reuse `LiteralTranscript.samp` for the first 33 rows. Its final-row
  construction uses the same sigma map and `final_sigma_rho` at line 246.
- `R1LiteralTranscript.lean:68` calls `UnifiedSampler.samp` with the selected
  parameters. `R1SelectedTranscriptParams.lean:39` defines params; line 47 installs sigma and line 49 sets
  `rounds := 33`. `R1UnifiedSampler.lean:50` is the sampler schedule; lines 64–66
  select the row-31 query chain versus ordinary duplex sampling.
- `R1SelectedChallengeMapCore.lean:8`: row 27 is `R0C.ModuloField.gamma`, rows
  28/29/30 are `ordinary`, row 31's field placeholder is zero, and all other
  rows are `R0P.SemSource.semChal`. Thus qm31 is a FOUR-coordinate positional
  sample, not a natural-number cast into the field.
- `R0P/SemD2.lean:180` defines `qm31Rank`; line 183 defines `qm31Sample` as
  reduction of `blockRank` modulo P^4 followed by that rank equivalence;
  line 206 defines `semChal`. `R0C/ModuloField.lean:20` defines little-endian
  `blockRank`, line 22 gives the byte-weight sum, lines 35/44 define the wide
  positional decoder/equivalence, and lines 76/79/82 define ordinary/gammaNZ/gamma.
  `R1SelectedSamplerRanks.lean:12,18,25,32` supplies the selected rank links.
- `R0P/CircleSampler.lean:175` is the TOTAL parameter map with row fallback;
  lines 182/185 are row-specific versions; lines 188/189 are `circleSample0/1`
  applied to `qm31Sample`. `R1SelectedChallengeMap.lean:31,36,41` identifies the
  row-25/26 parameters and typed circle views. The emitted singular/subfield
  paths must refine the fallback, not be discarded as a nonzero precondition.
- `R1QuerySamplerBridge.lean:17` asks the absorb address then eagerly issues
  eight squeeze/advance pairs; lines 23–29 identify its value.
  `R1QueryFirstRead.lean:21` calls `R0C.V3.Q22.scanOut 8 q0`.
  `R0C/V3/Q22Law.lean:22` is the bounded query derivation and line 95 its empty
  initial scanner. `AspisV8R19/Q22WordScan.lean:13,14,21` defines keep, scan and
  finish; `AspisV8R19/SamplerWords.lean:9,23,32` defines LE words, masking and
  eight candidates. `scan []` returns false even at a stop boundary, matching
  the emitted scan's after-eight-words branch; the next block detects it.
  No early-stop oracle program was substituted for the eager model chain.

Pinned emission references: `AspisX1/Funs.lean:9544,9569,9582` division body,
loop and pass; `9595,9636,9668` qm31 rank loops; `11603,11644,11677` eight-digit
rank loops; `11528` carry body; `11695` gamma; `22792` circle; `22807`
semantic circle; `2910,2963,3036` bounded scanner, scan and query-pair wrapper.
These are the source files whose verifier hashes the environment check verified.

### Hypotheses, trust and domain audit

- Main `qm31_div_pass_refines` and `qm31_div_pass_value`: NO hypotheses beyond
  their arbitrary eight-word input. They prove total success, so no fail/div
  branch is hidden. Their local division lemmas use the named loop bounds
  `n ≤ 8`, `j.val = n`, positive j, word < 2^32 and remainder < P. Fixed entry
  values discharge them, and modulo preserves the invariant.
- Generic natural-number `divide_invariant` assumes only its displayed prefix
  equation, bounded words and bounded remainder. `prefix_step` assumes its
  algebraic prefix equation. They are local generic lemmas, not assumptions
  of the final emitted refinement.
- Gamma's displayed n < 2^256, d < P^8, q < 257 and n=q*P^8+d are mathematical
  preconditions. Their connection to emitted `low_base_p_digits` is still owed;
  they are not retained assumptions of a claimed full sampler theorem.
- `circle_validated_deployed_eq` retains exactly
  `AspisContracts.RuntimeSha256Value.digest H`, the allowed runtime trust row.
  It assumes no circle outcome, parser fact or field-operation fact.
- `AspisDigFieldNeeds.lean` states the exact **undischarged P0-ABS merge needs**
  as Prop-valued defs `FieldFact_QM31_{mul,square,add,sub,try_inv}`. Every operation
  requests canonical closure plus its existing model-field value. try_inv
  separately states zero -> ok none and nonzero -> ok (some inverse).
  These defs are not axioms, are not assumed by any established round-3 theorem,
  and do not carry a sampler-refinement conclusion. No lower-level reduce_u64
  hypothesis is needed directly in this lane if P0-ABS supplies those operation
  facts. The definitions list the exact shapes for lead discharge at merge.
- The remaining QueryScan proof must handle success versus clean exhaustion,
  including selected continuation state. The private scanner invariants
  accepted_len ≤ 22 and draws ≤ 64 must be established from Default and
  preserved. Arbitrary malformed emitted scanner states also need the common
  ruling's exact case split; do not silently assume all exported Lean states
  satisfy the Rust private-field invariant. The whole sampler starts from
  Default, so this is proof work rather than an additional trust assumption.
- circle_validated additionally owes InvalidRow and RowOrder paths and the
  validated-record representation/caller obligations. Inverse zero and subfield
  membership go to the row-specific fallback in circle_sample. No branch was
  erased or claimed proved by importing field-need definitions.

All new arithmetic/source theorems audit to a subset of propext,
Classical.choice, Quot.sound. The deployed circle equality additionally prints
`solana_hash.Hash` and `solana_hash.Hash.to_bytes` (SdkTypeModels / HM-A),
`solana_sha256_hasher.hashv` (RuntimeSha256Value), and
`core.result.Result.unwrap_or_else` (CoreOptionResultCombinators / HM-C).
These are pinned external declarations, with rows in
`ASPIS-VERIFIER-TRUST-MAP-d634ff96a62.tsv` (research `3dbb6b35d88`). The latter
combinator is not evaluated by this transport proof: rewriting the identical
Digest32 argument gives equality of the whole term. No behaviour contract for
unwrap_or_else is assumed or inferred here; a circle execution refinement will
need its ordinary Result combinator contract. No other external or new axiom
appears in a successful new theorem's audit.

### Validation and evidence

Every launch checked `test ! -e W/p0/HOLD` first; HOLD was absent. Every attempt
used `FV_CAP_G=8 bash W/fv_slot.sh <attempt> 180 ...` and the pinned lean binary
with `-j1 -M7000 -DElab.async=false`. The verifier-only LEAN_PATH is
`W/p0/dig/objs:$(cat W/p0/lead/lean_path_verifier.txt)`. Every scope recorded
MemoryHigh=6442450944, MemoryMax=8589934592, MemorySwapMax=0. There was at most one
lane compile scope at a time; lane footprint after this round was 9.8 MiB.
Dependencies were referenced from the pinned cached object sets; no cold build,
package replay, generated certificate build, runtime gate or unchanged full
regression ran. The second join imported the subsequently added bounds/field
need modules; it was a changed source, not an unchanged replay.

Full argv, exit, wall time, peak RSS, no-swap limits, cgroup peak/admission,
source revision/hash where captured, stdout/axiom audit and stderr for EVERY
attempt are in `P0-DIG-R3-COMPILES.json`. Failed development attempts are retained,
including compiler-produced sorryAx diagnostics; none is acceptance evidence.
**Evidence limitation:** early failed development source overlays were replaced
before per-attempt hashes were saved. Their JSON source hashes are explicitly
null; they must not be treated as reproducible release results. Every final
successful module and both joins have exact source hashes. No missing failed
hash is replaced by a hash of a different source. Attempt DIG3-division-1 did
not invoke Lean (wrong binary path, exit 127); the corrected path was taken
from the prior round's receipt before further compilation.

Successful final module checks (wall / peak RSS KiB, zero swaps in time.log):

- `DIG3-division-4`: exit 0, 0:02.56, 3119644 KiB; source `5aa5e7dd165486f5bd3b4cf778ef1ed1321d4eff021a87ee5070c0f954e66ea9`.
- `DIG3-division-loop-3`: exit 0, 0:01.73, 3113260 KiB; source `b7b3e6f3c42b7b7d0119054a5b55fd124baf1938961b850b7192e096222aaeec`.
- `DIG3-division-rank-3`: exit 0, 0:04.19, 3125088 KiB; source `57ca25a66eb118548bb1a05d170fabc6043ddb6880054f83b4f455405a092dc0`.
- `DIG3-division-source-10`: exit 0, 0:01.70, 3111832 KiB; source `ea5da10a91b5f1bf21f423aea6ec725dc9a1254f1601e37989e2780f405fac85`.
- `DIG3-field-needs-1`: exit 0, 0:01.30, 3092352 KiB; source `c2806e2eaf8e90eeefc703c6d5ee25314d3a4f96a78ae1ae0a05c2b62c4a4c82`.
- `DIG3-gamma-arithmetic-3`: exit 0, 0:01.70, 3114584 KiB; source `3407bf5ccc02b84e564fb27c41351f57c80ce8b9cc28ab3f1def452ea03fb513`.
- `DIG3-join-2`: exit 0, 0:01.77, 4157996 KiB; source `45fb22d269c5508aea93e72f60aa7d899ee36cfa6760174c573fd71423989960`.
- `DIG3-sampler-bounds-1`: exit 0, 0:01.43, 3100620 KiB; source `61757d376c0b054d5015fd7bc3eaadf4daf52de5c96e7b3be377d6344aec1d74`.

### Complete statements and locations

All references below are within namespace `AspisRefine.SamplerDivision` unless
explicitly marked otherwise. Definitions in the linked source files fix every
abbreviation; B=2^32, P=2^31−1, prefixValue is the little-endian weighted rank of
the first n words. The formal sources are the authoritative statements.

#### AspisDigDivision.lean

Source SHA-256: `5aa5e7dd165486f5bd3b4cf778ef1ed1321d4eff021a87ee5070c0f954e66ea9`.

`step_bounds` — [AspisDigDivision.lean:15](../lean/refine/AspisDigDivision.lean#L15). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem step_bounds (r w : Nat) (hr : r < P) (hw : w < B) :
    r * B < 2^64 ∧ dividend r w < P * B ∧
    dividend r w < 2^64 ∧ dividend r w / P < B ∧
    dividend r w % P < P
```

`prefix_step` — [AspisDigDivision.lean:25](../lean/refine/AspisDigDivision.lean#L25). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem prefix_step (n q r w : Nat) (inv : n = P*q+r) :
    n*B+w = P*(q*B + dividend r w / P) + dividend r w % P
```

`divide_invariant` — [AspisDigDivision.lean:43](../lean/refine/AspisDigDivision.lean#L43). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem divide_invariant (ws : List Nat) (n q r : Nat)
    (inv : n = P*q+r) (hr : r < P) (hw : ∀ w ∈ ws, w < B) :
    rank n ws = P*(divide q r ws).1 + (divide q r ws).2 ∧
    (divide q r ws).2 < P
```

`divide_correct` — [AspisDigDivision.lean:55](../lean/refine/AspisDigDivision.lean#L55). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem divide_correct (ws : List Nat) (hw : ∀ w ∈ ws, w < B) :
    divide 0 0 ws = (rank 0 ws / P, rank 0 ws % P)
```

`remainder_shift_no_wrap` — [AspisDigDivision.lean:65](../lean/refine/AspisDigDivision.lean#L65). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem remainder_shift_no_wrap (r : U64) (hr : r.val < P) :
    (U64.wrapping_shl r 32#u32).val = r.val * B
```

`quotient_cast_no_wrap` — [AspisDigDivision.lean:74](../lean/refine/AspisDigDivision.lean#L74). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem quotient_cast_no_wrap (r w : Nat) (hr : r < P) (hw : w < B)
    (d : U64) (hd : d.val = dividend r w / P) :
    (UScalar.cast .U32 d).val = dividend r w / P
```

#### AspisDigDivisionSource.lean

Source SHA-256: `ea5da10a91b5f1bf21f423aea6ec725dc9a1254f1601e37989e2780f405fac85`.

`wordJoin_val` — [AspisDigDivisionSource.lean:14](../lean/refine/AspisDigDivisionSource.lean#L14). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem wordJoin_val (r : U64) (w : U32) (hr : r.val < P) :
    (wordJoin r w).val = dividend r.val w.val
```

`wordQuot_val` — [AspisDigDivisionSource.lean:24](../lean/refine/AspisDigDivisionSource.lean#L24). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem wordQuot_val (r : U64) (w : U32) (hr : r.val < P) :
    (wordQuot r w).val = dividend r.val w.val / P
```

`wordRem_val` — [AspisDigDivisionSource.lean:32](../lean/refine/AspisDigDivisionSource.lean#L32). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem wordRem_val (r : U64) (w : U32) (hr : r.val < P) :
    (wordRem r w).val = dividend r.val w.val % P
```

`wordRem_bound` — [AspisDigDivisionSource.lean:37](../lean/refine/AspisDigDivisionSource.lean#L37). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem wordRem_bound (r : U64) (w : U32) (hr : r.val < P) :
    (wordRem r w).val < P
```

`index_sub_no_wrap` — [AspisDigDivisionSource.lean:43](../lean/refine/AspisDigDivisionSource.lean#L43). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem index_sub_no_wrap (j : Usize) (hj : 0 < j.val) :
    (Usize.wrapping_sub j 1#usize).val = j.val-1
```

`divP_eq` — [AspisDigDivisionSource.lean:53](../lean/refine/AspisDigDivisionSource.lean#L53). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem divP_eq (d : U64) :
    (d / 2147483647#u64 : Result U64) =
      .ok ⟨BitVec.udiv d.bv (2147483647#u64).bv⟩
```

`remP_eq` — [AspisDigDivisionSource.lean:59](../lean/refine/AspisDigDivisionSource.lean#L59). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem remP_eq (d : U64) :
    (d % 2147483647#u64 : Result U64) =
      .ok ⟨BitVec.umod d.bv (2147483647#u64).bv⟩
```

`div_body` — [AspisDigDivisionSource.lean:67](../lean/refine/AspisDigDivisionSource.lean#L67). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem div_body (rank : Aeneas.Std.Array U32 8#usize) (r : U64) (j : Usize)
    (hj : 0 < j.val) (h8 : j.val ≤ 8) :
    let j' := Usize.wrapping_sub j 1#usize
    let w := SamplerDecode.limb rank ⟨j'.val, by rw [index_sub_no_wrap j hj]; omega⟩
    aspis_r1_cost_probe.sampler.qm31_div_pass_loop.body rank r j =
      .ok (.cont (Array.from (rank.val.set j'.val (wordQuot r w)) (by simp),
        wordRem r w, j'))
```

#### AspisDigDivisionLoop.lean

Source SHA-256: `b7b3e6f3c42b7b7d0119054a5b55fd124baf1938961b850b7192e096222aaeec`.

`pass_remainder_bound` — [AspisDigDivisionLoop.lean:16](../lean/refine/AspisDigDivisionLoop.lean#L16). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem pass_remainder_bound (n : Nat) (h : n ≤ 8) (a : Words) (r : U64)
    (hr : r.val < P) : (pass n h a r).2.val < P
```

`loop_eq_pass` — [AspisDigDivisionLoop.lean:24](../lean/refine/AspisDigDivisionLoop.lean#L24). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem loop_eq_pass (n : Nat) (h : n ≤ 8) (a : Words) (r : U64) (j : Usize)
    (hj : j.val = n) :
    aspis_r1_cost_probe.sampler.qm31_div_pass_loop a r j = .ok (pass n h a r)
```

`div_pass_total` — [AspisDigDivisionLoop.lean:50](../lean/refine/AspisDigDivisionLoop.lean#L50). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem div_pass_total (a : Words) :
    aspis_r1_cost_probe.sampler.qm31_div_pass a =
      .ok ((pass 8 (by omega) a 0#u64).1,
        UScalar.cast .U32 (pass 8 (by omega) a 0#u64).2) ∧
    (UScalar.cast .U32 (pass 8 (by omega) a 0#u64).2).val =
        (pass 8 (by omega) a 0#u64).2.val ∧
    (pass 8 (by omega) a 0#u64).2.val < P
```

#### AspisDigDivisionRank.lean

Source SHA-256: `57ca25a66eb118548bb1a05d170fabc6043ddb6880054f83b4f455405a092dc0`.

`value_append` — [AspisDigDivisionRank.lean:11](../lean/refine/AspisDigDivisionRank.lean#L11). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem value_append (xs ys : List U32) :
    value (xs++ys) = value xs + B^xs.length*value ys
```

`prefix_succ` — [AspisDigDivisionRank.lean:19](../lean/refine/AspisDigDivisionRank.lean#L19). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem prefix_succ (a : Words) (n : Nat) (hn : n < 8) :
    prefixValue a (n+1) = prefixValue a n + B^n*(SamplerDecode.limb a ⟨n,hn⟩).val
```

`pass_high` — [AspisDigDivisionRank.lean:27](../lean/refine/AspisDigDivisionRank.lean#L27). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem pass_high (n : Nat) (h : n ≤ 8) (a : Words) (r : U64) (i : Fin 8)
    (hi : n ≤ i.val) :
    SamplerDecode.limb (pass n h a r).1 i = SamplerDecode.limb a i
```

`prefix_set` — [AspisDigDivisionRank.lean:38](../lean/refine/AspisDigDivisionRank.lean#L38). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem prefix_set (a : Words) (n : Nat) (w : U32) :
    prefixValue (Array.from (a.val.set n w) (by simp)) n = prefixValue a n
```

`pass_rank` — [AspisDigDivisionRank.lean:46](../lean/refine/AspisDigDivisionRank.lean#L46). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem pass_rank (n : Nat) (h : n ≤ 8) (a : Words) (r : U64) (hr : r.val < P) :
    r.val*B^n + prefixValue a n =
      P*prefixValue (pass n h a r).1 n + (pass n h a r).2.val
```

`div_pass_rank` — [AspisDigDivisionRank.lean:73](../lean/refine/AspisDigDivisionRank.lean#L73). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem div_pass_rank (a : Words) :
    let out := pass 8 (by omega) a 0#u64
    prefixValue out.1 8 = prefixValue a 8 / P ∧
    out.2.val = prefixValue a 8 % P
```

`qm31_div_pass_refines` — [AspisDigDivisionRank.lean:86](../lean/refine/AspisDigDivisionRank.lean#L86). Complete emitted division-helper refinement to natural-number quotient/remainder; no byte-to-model sampler equality.

```lean
theorem qm31_div_pass_refines (a : Words) :
    ∃ (out : Words) (rem : U32),
      aspis_r1_cost_probe.sampler.qm31_div_pass a = .ok (out, rem) ∧
      prefixValue out 8 = prefixValue a 8 / P ∧
      rem.val = prefixValue a 8 % P ∧ rem.val < P
```

#### AspisDigGammaArithmetic.lean

Source SHA-256: `3407bf5ccc02b84e564fb27c41351f57c80ce8b9cc28ab3f1def452ea03fb513`.

`gamma_quotient_bound` — [AspisDigGammaArithmetic.lean:9](../lean/refine/AspisDigGammaArithmetic.lean#L9). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem gamma_quotient_bound (n : Nat) (hn : n < 2^256) : n / P^8 < 257
```

`gamma_increment_no_wrap` — [AspisDigGammaArithmetic.lean:15](../lean/refine/AspisDigGammaArithmetic.lean#L15). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem gamma_increment_no_wrap (n : Nat) (hn : n < 2^256) :
    n / P^8 + 1 < 2^32
```

`gamma_digit_sum_no_wrap` — [AspisDigGammaArithmetic.lean:22](../lean/refine/AspisDigGammaArithmetic.lean#L22). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem gamma_digit_sum_no_wrap (digit carry : Nat) (hd : digit < P)
    (hc : carry ≤ 257) : digit + carry < 2^32
```

`gamma_fold` — [AspisDigGammaArithmetic.lean:29](../lean/refine/AspisDigGammaArithmetic.lean#L29). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem gamma_fold (n d q : Nat) (hinv : n = q*P^8+d)
    (hd : d < P^8) (hq : q < 257) :
    (if P^8 ≤ d+q+1 then d+q+2-P^8 else d+q+1) = n % (P^8-1)+1
```

`gamma_increment_exact` — [AspisDigGammaArithmetic.lean:39](../lean/refine/AspisDigGammaArithmetic.lean#L39). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem gamma_increment_exact (q : U32) (hq : q.val < 257) :
    (U32.wrapping_add q 1#u32).val = q.val+1
```

`carry_add_exact` — [AspisDigGammaArithmetic.lean:47](../lean/refine/AspisDigGammaArithmetic.lean#L47). Local mathematical or source-helper theorem; not a full sampler/model refinement.

```lean
theorem carry_add_exact (d c : U32) :
    (U64.wrapping_add (core.convert.num.FromU64U32.from d)
      (core.convert.num.FromU64U32.from c)).val = d.val+c.val
```

#### AspisDigSamplerBounds.lean

Source SHA-256: `61757d376c0b054d5015fd7bc3eaadf4daf52de5c96e7b3be377d6344aec1d74`.

`small_increment` — [AspisDigSamplerBounds.lean:9](../lean/refine/AspisDigSamplerBounds.lean#L9). AspisRefine.SamplerBounds namespace; width-generic local S1 bound; caller invariants are separate.

```lean
theorem small_increment (i : Usize) (hi : i.val < 64) :
    (Usize.wrapping_add i 1#usize).val = i.val+1
```

`word_offset` — [AspisDigSamplerBounds.lean:17](../lean/refine/AspisDigSamplerBounds.lean#L17). AspisRefine.SamplerBounds namespace; width-generic local S1 bound; caller invariants are separate.

```lean
theorem word_offset (i : Usize) (hi : i.val < 8) :
    (Usize.wrapping_mul 4#usize i).val = 4*i.val
```

`word_byte_offset` — [AspisDigSamplerBounds.lean:25](../lean/refine/AspisDigSamplerBounds.lean#L25). AspisRefine.SamplerBounds namespace; width-generic local S1 bound; caller invariants are separate.

```lean
theorem word_byte_offset (i k : Usize) (hi : i.val < 8) (hk : k.val ≤ 3) :
    (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) k).val = 4*i.val+k.val ∧
    4*i.val+k.val < 32
```

#### AspisDigFieldNeeds.lean

Source SHA-256: `c2806e2eaf8e90eeefc703c6d5ee25314d3a4f96a78ae1ae0a05c2b62c4a4c82`.

Exact field needs, definitions only; no established theorem takes them as hypotheses.

```lean
def FieldFact_QM31_mul : Prop :=
  ∀ x y : CircleK, CanonQM31 x → CanonQM31 y →
    ∃ z, aspis_core.field.QM31.mul x y = .ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x * absQM31 y

def FieldFact_QM31_square : Prop :=
  ∀ x : CircleK, CanonQM31 x →
    ∃ z, aspis_core.field.QM31.square x = .ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x ^ 2

def FieldFact_QM31_add : Prop :=
  ∀ x y : CircleK, CanonQM31 x → CanonQM31 y →
    ∃ z, aspis_core.field.QM31.add x y = .ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x + absQM31 y

def FieldFact_QM31_sub : Prop :=
  ∀ x y : CircleK, CanonQM31 x → CanonQM31 y →
    ∃ z, aspis_core.field.QM31.sub x y = .ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x - absQM31 y

/-- Includes the zero case, rather than presupposing inverse totality. -/
def FieldFact_QM31_try_inv : Prop :=
  ∀ x : CircleK, CanonQM31 x →
    (absQM31 x = 0 → aspis_core.field.QM31.try_inv x = .ok none) ∧
    (absQM31 x ≠ 0 → ∃ z, aspis_core.field.QM31.try_inv x = .ok (some z) ∧
      CanonQM31 z ∧ absQM31 z = (absQM31 x)⁻¹)
```

#### AspisDigRound3.lean

Source SHA-256: `45fb22d269c5508aea93e72f60aa7d899ee36cfa6760174c573fd71423989960`.

`qm31_div_pass_value` — [AspisDigRound3.lean:16](../lean/refine/AspisDigRound3.lean#L16). Complete emitted division-helper refinement to natural-number quotient/remainder; no byte-to-model sampler equality.

```lean
theorem qm31_div_pass_value (a : Words) :
    (do let (out, rem) ← aspis_r1_cost_probe.sampler.qm31_div_pass a
        Result.ok (prefixValue out 8, rem.val)) =
      .ok (prefixValue a 8 / P, prefixValue a 8 % P)
```

`circle_validated_deployed_eq` — [AspisDigRound3.lean:26](../lean/refine/AspisDigRound3.lean#L26). AspisRefine namespace; conditional deployed-to-ideal instance transport; no circle model equality.

```lean
theorem circle_validated_deployed_eq (H : Oracle)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (self : SemanticTranscript.T)
    (record : aspis_r1_cost_probe.r1_wire.ValidatedRecord) :
    aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated
      SolanaDigest.Insts.Aspis_coreDigestDigest32 self record =
    aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated (dig H) self record
```

### Round-3 handoff

Established: unconditional value refinement of the pinned qm31_div_pass over
all eight-u32 inputs, including total success, array positional quotient,
residue and its bound; symbolic loop invariant; exact decrement, shift, OR,
quotient/residue casts; gamma quotient/end-around-carry arithmetic and actual
u32/u64 additions; width-generic sampler/scanner index bounds; conditional
whole-Result circle deployed transport. No new ordered-trace work.

Assumptions: none for the final division theorem; the existing named runtime
contract for the deployed transport. Local math bounds are displayed above.
Five exact field-operation needs are definitions for P0-ABS, unused as premises
of established results. No sampler equality was assumed.

Validation: smallest new modules, dependent source/loop/rank bridges and changed
final join compiled in capped scopes against cached pinned dependencies. All
successful axioms audits are accepted. Earlier failed development hashes were
not all retained; this evidence limitation is explicit in the JSON.

Remaining: qm31_digits and low_base_p_digits byte initialisation, four/eight-pass
base-P output identification and decoder/model rank correspondence; source carry
loop to gamma arithmetic; QueryScan/query_words/queries_from_pairs success and
exhaustion plus continuation-state equality; circle parameter/row fallback and
SemanticTranscript.circle_validated model refinement using the named field
facts and external combinator contract. These are unfinished proof obligations,
not a claimed counterexample or environment block. Scalar/scalar_k/queries have
not reached their requested full model value equalities.

Next concrete deliverable: prove each initial u32 word equals SamplerWords.word,
then induct the four/eight base-P digit loops using qm31_div_pass_value and
reuse the Round-2 decoder bridge. Status: target not yet established.


## Round 4

16 November 2026. Round-3 base `c3e18ea85fd`; merged `origin/future-version`
in one merge operation, without conflicts. Merge/source revision for all
round-4 compile receipts: `cd543b62f5756e87e0501b1738e51e191d1ea38b`.
Read `/Users/dominic/ZK/AGENTS.md` completely. The opening
`bash W/p0/env/check_env.sh` passed all four pinned emission SHA-256 checks.
No Rust, emission, model, Aeneas library, wallet, or key was changed.

### Claims established and limits

The interface is pointwise value equality under `dig H`, following research
`839047d2afe`. No new ordered-query-log or Phase 3 experiment transport is claimed.

1. **All five field needs are discharged.** `AspisDigFieldFacts.lean` proves
   `fieldFact_QM31_{mul,square,add,sub,try_inv}` directly from merged P0-ABS.
   The before/after statements are exactly the unchanged `FieldFact` definitions
   recorded in round 3: canonical inputs, successful canonical outputs, model
   operation equality, and separate zero/nonzero inverse branches. No corrected
   shape, extra canonicality premise, or renamed field assumption is needed.
   These are operation refinements packaged as the original Prop definitions,
   not newly assumed contracts. The existing circle deployed-instance transport
   already retained only RuntimeSha256Value; field needs are now proved facts.
   **This does not establish a circle source-to-model theorem.**
2. **Byte-word and digit loops.** `word_model` identifies the exact U32 LE
   reader with `AspisV8R19.SamplerWords.word`. `load_total` / `loaded_rank`
   connect both identical emitted byte-loading loops to the existing model's
   blockRank. `four_loop`, `eight_loop`, `iterate_rank`, and `iterate_digit`
   prove the actual emitted four/eight-pass loops, including exact increments,
   arbitrary-u32 input domain, quotient rank, digit order, and remainder bounds.
   No PlatformWord64 or input-field canonicality hypothesis is required.
3. **QM31 and ordinary models.** `qm31_sample_refines` gives total successful
   canonical QM31 output with abstraction equal to `R0P.SemSource.qm31Sample`.
   `ordinary_sample_model` gives the pointwise abstract Result equality to
   `R0C.ModuloField.ordinary`. The model is unchanged: positional tuple decoding,
   rather than casting the whole rank into a field.
4. **Gamma.** `loop_carry` ties structural carry recursion to the emitted
   add_small_base_p loop. `carry_equation`, `carry_canon`, and `add_division`
   prove its exact positional equation, canonical closure, and quotient/remainder.
   `gamma_total` is a total source return equation on every 32-byte emitted array.
   `gamma_digits_rank` proves final rank = blockRank mod (P^8-1) + 1;
   `gamma_sample_model` gives the exact existing `R0C.ModuloField.gamma` value.
   Both source carry branches are covered, not replaced by a non-wrap premise.
5. **Transcript scalar values.** `scalar_k_model` gives the QM31 model value
   and exact emitted continuation state. `scalar_model` gives both Bool modes
   of scalar, including gamma, with exact continuation state. Each assumes only
   arbitrary H/state/payload and the byte-frame row bound row.val < 96 already
   used by the transcript byte refinement. These are pointwise local transcript
   refinements, not a full selected-protocol row schedule or top security join.
6. **Bounded scanner loop.** `body_next` and `body_stop` cover duplicate,
   append, and terminal branches. `loop_refines` proves exact accepted-word
   order, draw count, stop flag, and invariant preservation against the existing
   Q22WordScan.scan, for any eight U32 words and a valid private scanner state.
   `default_initial` and `initial_loop_refines` discharge the private-state
   bounds from the actual emitted Default state, with no hypotheses on words.
   `finish_refines` covers successful finish versus clean exhaustion. Its
   observation returns `some` for Ok and DrawLimitExhausted; the other two
   QuerySampleError constructors map to none, and the theorem proves the finish
   method never emits them on the covered domain. The constant source draw-limit
   metadata is not part of the model's Except Nat value.

**Round 4 is incomplete.** There is no full Transcript.queries / queries_from_pairs
model equality or circle model refinement. The scanner-loop theorem is a complete
local source-helper refinement, not a proof of byte-to-candidate production,
block-pair selection, selected continuation state, or transcript wrapper.
No counterexample on a model-covered domain was found. No missing proof has been
replaced by a correctness hypothesis.

### Hypotheses and caller obligations

All full sampler theorems (`qm31_sample_refines`, `ordinary_sample_model`,
`gamma_sample_model`) quantify only over arbitrary model State, represented by
bytesOf. This representation is exactly 32 bytes, the entire emitted sampler
input type. No nonzero-input, retry, canonical-input, randomness, independence,
or fresh-oracle assumption is added. `dig H` supports arbitrary H, including
constant and adversarial response functions.

The field-fact Props have canonical-input implications, justified by P0-ABS's
actual operation domain. Output canonicality is proved. The inverse's zero
case returns successful none and is not identified with a field inverse.
Scalar theorem row.val < 96 is the explicitly recorded emitted byte-frame domain;
callers owe the selected row schedule and its row bound. Payload length is arbitrary
within the emitted Slice type; no new exact-length parser premise was introduced.

Generic arithmetic lemmas quantify over their displayed natural-number bounds
and algebraic equations; these are local mathematical lemmas. Generic source-loop
lemmas use displayed loop-index bounds and state bounds, not a field/source-model
conclusion. `QueryScan.Invariant` means accepted_len.val <= 22 and draws.val <= 64;
it contains no refinement fact. `next_invariant`, `initial_invariant`,
`default_initial`, and `initial_loop_refines` prove/preserve it from the actual
entry state. Arbitrary manually constructed malformed scanner states are not
silently included in `loop_refines`: their exact whole-domain classification is
still owed if that helper is exposed independently. From Default, the whole scan
path requires no such additional assumption.

No new runtime contract is assumed by any round-4 theorem. All newly proved
claims audit to a subset of propext, Classical.choice, Quot.sound. No pinned
external axiom occurs in their successful audit output. Existing RuntimeSha256Value
transport evidence from previous rounds is reused, not reproved or strengthened.

### Remaining proof work and external-boundary finding

The exact next deliverable is the query candidate producer: prove the emitted
r0_transcript.block_rank closure/from_fn result equals the loaded words, then
identify query_words' eighteen-bit mask. Unlike the scalar digit loops,
query_words calls opaque `core.array.Array.map`. This is declared at pinned
verifier native/src/AspisX1/FunsExternal.lean:60 and appears in trust-map line 5,
`core::array::{[T; N]}::map`, **CoreArraySliceOps (HM-D)**, with query_words as a
caller. It cannot be evaluated from an opaque declaration alone. Supply a named
Prop-valued stateless-map contract in the lead's per-row contract format before
using its behavior. No such contract or new axiom was smuggled into this round.
After candidate identification, compose the established scanner/finish results
through queries_from_pairs (including exhaustion and selected state) and the
already-reified seventeen digest calls in Transcript.queries.

Circle remains separate proof work: parameter-to-point arithmetic and canonical
constants, denominator-zero/subfield cases, both row-specific fallback points,
then sampler.circle_sample and SemanticTranscript.circle_validated error and
row-order branches. Its opaque Result.unwrap_or_else needs the ordinary combinator
contract from **CoreOptionResultCombinators (HM-C)**, trust-map line 12 (pinned
sampler.rs:145 caller). This was already identified in round 3. These facts do not
make the Rust obligations false; they mark the emitted external trust boundary.
The full circle result is not claimed unconditional by this record.

### Validation and resource evidence

Every compile used a fresh attempt name and checked HOLD immediately before launch;
HOLD was absent. Commands used FV_CAP_G=8, fv_slot.sh with timeout 180 seconds,
and Lean 4.36.0-rc2 `-j1 -M7000 -DElab.async=false`. LEAN_PATH was
`W/p0/dig/objs:W/p0/abs/objs:$(cat W/p0/lead/lean_path_verifier.txt)`.
The additional abs path references the merged lane's cached objects; no object
sets were copied. `P0-DIG-R4-DEPENDENCIES.json` records a SHA-256 comparison of all
46 repository-local modules in the final overlay closure against host dig/abs
sources: all match. Mathlib, Aeneas, model, environment and emission objects are
reused from the supplied pinned environment; no coherent release rebuild is claimed.

`P0-DIG-R4-COMPILES.json` records EVERY attempt, its exact argv/target, source
SHA-256 and source revision, exit, wall time, peak RSS, swaps, admission/cgroup
limits, stdout including #print axioms, and stderr. Failed development diagnostics
(including compiler-inserted sorryAx from errors) are retained as failures, never
as accepted proofs. Each attempt has its own hash, including failed attempts;
no failed hash was substituted with a later source's hash.

Development exception: DIG4-digit-loops-1 was launched before AspisDigWords
had a successful object; it failed immediately on the missing import (0.08 s),
with no theorem validation. Subsequent dependent attempts used the green
predecessor. This failed attempt is retained in the receipts.

The successful cadence was smallest changed module, dependent module, then one final overlay
join/audit (`DIG4-join-1`). No unchanged full regression or package-wide replay ran.
No build was memory-killed or rerun under a larger cap. Failed slow elaborations
were replaced with generic abstract-array/rank joins that prevent concrete
recurrence normalization. No source recurrence or large generated numerical cell
was discharged by native_decide, ofReduceBool, broad concrete simplification, or
new trust assumption. Final host lane footprint: 15 MiB, below 3 GiB.

Successful final checks (exit 0; peak RSS is KiB; each time.log reports zero swaps):

- `DIG4-field-facts-1`: `AspisDigFieldFacts.lean`; wall 0:01.45; peak RSS 3095320; SHA-256 `421eed2263cd9f6ae347d7998398e5c9d2e5d721277263c7393e05d979dceec3`.
- `DIG4-words-7`: `AspisDigWords.lean`; wall 0:02.49; peak RSS 3111268; SHA-256 `61d53bc64251f285cab4c9d585fd1e0f87bfbf3fad57ce9d32136e37c27edbb3`.
- `DIG4-word-rank-4`: `AspisDigWordRank.lean`; wall 0:04.39; peak RSS 3118600; SHA-256 `fbc4c9f7837eca6db16a64a80092cb1c1ec972d4d8a764f6d5a53b7b134f8988`.
- `DIG4-digit-loops-4`: `AspisDigDigitLoops.lean`; wall 0:03.27; peak RSS 3107788; SHA-256 `806124d1721b70d97d8b7da743fb2b6309a5f8b3c15e636668e2459166727836`.
- `DIG4-sampler-values-2`: `AspisDigSamplerValues.lean`; wall 0:02.71; peak RSS 4157200; SHA-256 `5af68982a148adb6bf824da54fd47d00cb88d5e50c0bda6aa7b99ab3923efdb7`.
- `DIG4-scalar-values-4`: `AspisDigScalarValues.lean`; wall 0:02.09; peak RSS 4157220; SHA-256 `0fd1f6f8518b027a15c9ac925cd89e5a4a03690affb35bd884e5229392cb910d`.
- `DIG4-carry-3`: `AspisDigCarry.lean`; wall 0:11.26; peak RSS 4176972; SHA-256 `e62e1716d5e16c184c3b220f2d989dbd4eb3d9493c07e475bffaa44720b90264`.
- `DIG4-carry-rank-8`: `AspisDigCarryRank.lean`; wall 0:04.41; peak RSS 4151384; SHA-256 `2524ecbbbad00f299c25fe097be0257c6612f2aecf9763445a6388e80ae9345e`.
- `DIG4-gamma-11`: `AspisDigGamma.lean`; wall 0:07.01; peak RSS 4160296; SHA-256 `710cb125e87ba127ff345af11b437911264807938de647cba63aee0142cf1dff`.
- `DIG4-scalar-model-1`: `AspisDigScalarModel.lean`; wall 0:05.15; peak RSS 4138364; SHA-256 `50f8e06795340d8a3722bfc5ce07c691b9cfcabe120b823556bd29c24a043bc8`.
- `DIG4-query-scan-5`: `AspisDigQueryScan.lean`; wall 0:04.36; peak RSS 3108844; SHA-256 `b65912f1eec51b954d89b7ccefe95af38c761811fa15d26904485ddbe3720148`.
- `DIG4-query-loop-4`: `AspisDigQueryLoop.lean`; wall 0:05.42; peak RSS 3100528; SHA-256 `45858949e05e438b064d04376e2d27a67bab5cd057c005f91006a471ca79310b`.
- `DIG4-join-1`: `AspisDigRound4.lean`; wall 0:06.84; peak RSS 4132772; SHA-256 `eb1777d59c67a9277ec3ac233ba73691363688cce748213ee99cdc7f083d0ce0`.

### Complete theorem statements and source locations

All statements below are new round-4 theorems. Their displayed arguments list
all hypotheses; the definitions and scope audit above explain the carriers and
local invariants. `AspisDigFieldFacts` establishes the original operation Props;
`AspisDigWords`, `AspisDigWordRank`, `AspisDigDigitLoops`, `AspisDigSamplerValues`,
`AspisDigCarry`, `AspisDigCarryRank`, `AspisDigGamma` establish the word/digit/field
source refinements and the explicitly generic mathematical steps described above.
`AspisDigScalarValues`/`AspisDigScalarModel` establish local transcript value/state
refinements. `AspisDigQueryScan`/`AspisDigQueryLoop` establish only the local scanner
claims described above, not the full query wrapper. None is a security theorem.

`fieldFact_QM31_mul` — [AspisDigFieldFacts.lean:10](../lean/refine/AspisDigFieldFacts.lean#L10). Scope and non-claims: module classification above.

```lean
theorem fieldFact_QM31_mul : FieldFact_QM31_mul
```

`fieldFact_QM31_square` — [AspisDigFieldFacts.lean:12](../lean/refine/AspisDigFieldFacts.lean#L12). Scope and non-claims: module classification above.

```lean
theorem fieldFact_QM31_square : FieldFact_QM31_square
```

`fieldFact_QM31_add` — [AspisDigFieldFacts.lean:14](../lean/refine/AspisDigFieldFacts.lean#L14). Scope and non-claims: module classification above.

```lean
theorem fieldFact_QM31_add : FieldFact_QM31_add
```

`fieldFact_QM31_sub` — [AspisDigFieldFacts.lean:16](../lean/refine/AspisDigFieldFacts.lean#L16). Scope and non-claims: module classification above.

```lean
theorem fieldFact_QM31_sub : FieldFact_QM31_sub
```

`fieldFact_QM31_try_inv` — [AspisDigFieldFacts.lean:18](../lean/refine/AspisDigFieldFacts.lean#L18). Scope and non-claims: module classification above.

```lean
theorem fieldFact_QM31_try_inv : FieldFact_QM31_try_inv
```

`fromLE_cons` — [AspisDigWords.lean:18](../lean/refine/AspisDigWords.lean#L18). Scope and non-claims: module classification above.

```lean
private theorem fromLE_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    (BitVec.fromLEBytes (b :: bs)).toNat =
      b.toNat + 256 * (BitVec.fromLEBytes bs).toNat
```

`word_value` — [AspisDigWords.lean:30](../lean/refine/AspisDigWords.lean#L30). Scope and non-claims: module classification above.

```lean
theorem word_value (b : DigestBytes) (j : Fin 8) :
    (word b j).val = (atByte b ⟨4*j.val,by omega⟩).val +
      256*(atByte b ⟨4*j.val+1,by omega⟩).val +
      65536*(atByte b ⟨4*j.val+2,by omega⟩).val +
      16777216*(atByte b ⟨4*j.val+3,by omega⟩).val
```

`atByte_bytesOf` — [AspisDigWords.lean:46](../lean/refine/AspisDigWords.lean#L46). Scope and non-claims: module classification above.

```lean
theorem atByte_bytesOf (s : State) (i : Fin 32) : atByte (bytesOf s) i = u8Of (s i)
```

`word_model` — [AspisDigWords.lean:49](../lean/refine/AspisDigWords.lean#L49). Scope and non-claims: module classification above.

```lean
theorem word_model (s : State) (j : Fin 8) :
    (word (bytesOf s) j).val = AspisV8R19.SamplerWords.word s j
```

`index32` — [AspisDigWords.lean:55](../lean/refine/AspisDigWords.lean#L55). Scope and non-claims: module classification above.

```lean
theorem index32 (b : DigestBytes) (i : Usize) (hi : i.val < 32) :
    Array.index_usize b i = .ok (atByte b ⟨i.val,hi⟩)
```

`body` — [AspisDigWords.lean:60](../lean/refine/AspisDigWords.lean#L60). Scope and non-claims: module classification above.

```lean
theorem body (b : DigestBytes) (a : SamplerDivision.Words) (i : Usize) (hi : i.val < 8) :
    aspis_r1_cost_probe.sampler.qm31_digits_loop0.body b a i =
      .ok (.cont (Array.from (a.val.set i.val (word b ⟨i.val,hi⟩)) (by simp),
        Usize.wrapping_add i 1#usize))
```

`loop_fill` — [AspisDigWords.lean:83](../lean/refine/AspisDigWords.lean#L83). Scope and non-claims: module classification above.

```lean
theorem loop_fill (b : DigestBytes) (n : Nat) (a : SamplerDivision.Words)
    (i : Usize) (h : i.val+n=8) :
    aspis_r1_cost_probe.sampler.qm31_digits_loop0 b a i =
      .ok (fill b n i.val (by omega) a)
```

`low_loop_eq` — [AspisDigWords.lean:104](../lean/refine/AspisDigWords.lean#L104). Scope and non-claims: module classification above.

```lean
theorem low_loop_eq (b : DigestBytes) (a : SamplerDivision.Words) (i : Usize) :
    aspis_r1_cost_probe.sampler.low_base_p_digits_loop0 b a i =
      aspis_r1_cost_probe.sampler.qm31_digits_loop0 b a i
```

`fill_low` — [AspisDigWordRank.lean:10](../lean/refine/AspisDigWordRank.lean#L10). Scope and non-claims: module classification above.

```lean
theorem fill_low (b : DigestBytes) (n i j : Nat) (h : i+n ≤ 8) (a : Words)
    (hj : j < i) (h8 : j < 8) :
    SamplerDecode.limb (fill b n i h a) ⟨j,h8⟩ = SamplerDecode.limb a ⟨j,h8⟩
```

`fill_digit` — [AspisDigWordRank.lean:21](../lean/refine/AspisDigWordRank.lean#L21). Scope and non-claims: module classification above.

```lean
theorem fill_digit (b : DigestBytes) (n i j : Nat) (h : i+n ≤ 8) (a : Words)
    (hij : i ≤ j) (hjn : j < i+n) :
    SamplerDecode.limb (fill b n i h a) ⟨j,by omega⟩ = word b ⟨j,by omega⟩
```

`loaded_limb` — [AspisDigWordRank.lean:38](../lean/refine/AspisDigWordRank.lean#L38). Scope and non-claims: module classification above.

```lean
theorem loaded_limb (b : DigestBytes) (i : Fin 8) :
    SamplerDecode.limb (loaded b) i = word b i
```

`filled` — [AspisDigWordRank.lean:42](../lean/refine/AspisDigWordRank.lean#L42). Scope and non-claims: module classification above.

```lean
theorem filled (b : DigestBytes) :
    fill b 8 0 (by omega) (Array.repeat 8#usize 0#u32) = loaded b
```

`load_total` — [AspisDigWordRank.lean:52](../lean/refine/AspisDigWordRank.lean#L52). Scope and non-claims: module classification above.

```lean
theorem load_total (b : DigestBytes) :
    aspis_r1_cost_probe.sampler.qm31_digits_loop0 b (Array.repeat 8#usize 0#u32) 0#usize =
      .ok (loaded b)
```

`value_ofFn` — [AspisDigWordRank.lean:58](../lean/refine/AspisDigWordRank.lean#L58). Scope and non-claims: module classification above.

```lean
theorem value_ofFn {n : Nat} (w : Fin n → U32) :
    value (List.ofFn w) = ∑ j : Fin n, (w j).val * B^j.val
```

`loaded_rank` — [AspisDigWordRank.lean:73](../lean/refine/AspisDigWordRank.lean#L73). Scope and non-claims: module classification above.

```lean
theorem loaded_rank (s : State) : prefixValue (loaded (bytesOf s)) 8 =
    (R0C.ModuloField.blockRank s).val
```

`pass_eq` — [AspisDigDigitLoops.lean:13](../lean/refine/AspisDigDigitLoops.lean#L13). Scope and non-claims: module classification above.

```lean
theorem pass_eq (a : Words) : aspis_r1_cost_probe.sampler.qm31_div_pass a =
    .ok (quotient a, residue a) := (div_pass_total a).1

theorem quotient_rank (a : Words) : prefixValue (quotient a) 8 = prefixValue a 8 / P
```

`quotient_rank` — [AspisDigDigitLoops.lean:16](../lean/refine/AspisDigDigitLoops.lean#L16). Scope and non-claims: module classification above.

```lean
theorem quotient_rank (a : Words) : prefixValue (quotient a) 8 = prefixValue a 8 / P
```

`residue_value` — [AspisDigDigitLoops.lean:19](../lean/refine/AspisDigDigitLoops.lean#L19). Scope and non-claims: module classification above.

```lean
theorem residue_value (a : Words) : (residue a).val = prefixValue a 8 % P
```

`residue_bound` — [AspisDigDigitLoops.lean:22](../lean/refine/AspisDigDigitLoops.lean#L22). Scope and non-claims: module classification above.

```lean
theorem residue_bound (a : Words) : (residue a).val < P
```

`four_body` — [AspisDigDigitLoops.lean:30](../lean/refine/AspisDigDigitLoops.lean#L30). Scope and non-claims: module classification above.

```lean
theorem four_body (a : Words) (ds : Array U32 4#usize) (i : Usize) (hi : i.val < 4) :
    aspis_r1_cost_probe.sampler.qm31_digits_loop1.body a ds i =
      .ok (.cont (quotient a, Array.from (ds.val.set i.val (residue a)) (by simp),
        Usize.wrapping_add i 1#usize))
```

`eight_body` — [AspisDigDigitLoops.lean:41](../lean/refine/AspisDigDigitLoops.lean#L41). Scope and non-claims: module classification above.

```lean
theorem eight_body (a ds : Words) (i : Usize) (hi : i.val < 8) :
    aspis_r1_cost_probe.sampler.low_base_p_digits_loop1.body a ds i =
      .ok (.cont (quotient a, Array.from (ds.val.set i.val (residue a)) (by simp),
        Usize.wrapping_add i 1#usize))
```

`four_loop` — [AspisDigDigitLoops.lean:52](../lean/refine/AspisDigDigitLoops.lean#L52). Scope and non-claims: module classification above.

```lean
theorem four_loop (n : Nat) (a : Words) (ds : Array U32 4#usize) (i : Usize)
    (h : i.val+n=4) : aspis_r1_cost_probe.sampler.qm31_digits_loop1 a ds i =
      .ok (iterate n i.val a ds).2
```

`eight_loop` — [AspisDigDigitLoops.lean:72](../lean/refine/AspisDigDigitLoops.lean#L72). Scope and non-claims: module classification above.

```lean
theorem eight_loop (n : Nat) (a ds : Words) (i : Usize)
    (h : i.val+n=8) : aspis_r1_cost_probe.sampler.low_base_p_digits_loop1 a ds i =
      .ok (iterate n i.val a ds)
```

`iterate_rank` — [AspisDigDigitLoops.lean:92](../lean/refine/AspisDigDigitLoops.lean#L92). Scope and non-claims: module classification above.

```lean
theorem iterate_rank {m : Usize} (n i : Nat) (a : Words) (ds : Array U32 m) :
    prefixValue (iterate n i a ds).1 8 = prefixValue a 8 / P^n
```

`iterate_low` — [AspisDigDigitLoops.lean:101](../lean/refine/AspisDigDigitLoops.lean#L101). Scope and non-claims: module classification above.

```lean
theorem iterate_low {m : Usize} (n i j : Nat) (a : Words) (ds : Array U32 m)
    (hj : j < i) (hm : j < m.val) :
    (iterate n i a ds).2.val[j]'(by simpa using hm) = ds.val[j]'(by simpa using hm)
```

`iterate_digit` — [AspisDigDigitLoops.lean:112](../lean/refine/AspisDigDigitLoops.lean#L112). Scope and non-claims: module classification above.

```lean
theorem iterate_digit {m : Usize} (n i j : Nat) (a : Words) (ds : Array U32 m)
    (hij : i ≤ j) (hjn : j < i+n) (hm : j < m.val) :
    ((iterate n i a ds).2.val[j]'(by simpa using hm)).val =
      (prefixValue a 8 / P^(j-i)) % P
```

`qm31_digits_total` — [AspisDigSamplerValues.lean:22](../lean/refine/AspisDigSamplerValues.lean#L22). Scope and non-claims: module classification above.

```lean
theorem qm31_digits_total (b : DigestBytes) :
    aspis_r1_cost_probe.sampler.qm31_digits b = .ok (digits4 b)
```

`low_digits_total` — [AspisDigSamplerValues.lean:28](../lean/refine/AspisDigSamplerValues.lean#L28). Scope and non-claims: module classification above.

```lean
theorem low_digits_total (b : DigestBytes) :
    aspis_r1_cost_probe.sampler.low_base_p_digits b =
      .ok (digits8 b, SamplerDecode.limb (remaining b) 0)
```

`digit4` — [AspisDigSamplerValues.lean:38](../lean/refine/AspisDigSamplerValues.lean#L38). Scope and non-claims: module classification above.

```lean
theorem digit4 (s : State) (j : Fin 4) :
    (SamplerDecode.limb4 (digits4 (bytesOf s)) j).val =
      (R0C.ModuloField.blockRank s).val / P^j.val % P
```

`digit8` — [AspisDigSamplerValues.lean:45](../lean/refine/AspisDigSamplerValues.lean#L45). Scope and non-claims: module classification above.

```lean
theorem digit8 (s : State) (j : Fin 8) :
    (SamplerDecode.limb (digits8 (bytesOf s)) j).val =
      (R0C.ModuloField.blockRank s).val / P^j.val % P
```

`remaining_rank` — [AspisDigSamplerValues.lean:52](../lean/refine/AspisDigSamplerValues.lean#L52). Scope and non-claims: module classification above.

```lean
theorem remaining_rank (s : State) : prefixValue (remaining (bytesOf s)) 8 =
    (R0C.ModuloField.blockRank s).val / P^8
```

`low_digit` — [AspisDigSamplerValues.lean:56](../lean/refine/AspisDigSamplerValues.lean#L56). Scope and non-claims: module classification above.

```lean
theorem low_digit (n m j : Nat) (hj : j < m) :
    (n % P^m / P^j) % P = n / P^j % P
```

`qm31_sample_total` — [AspisDigSamplerValues.lean:70](../lean/refine/AspisDigSamplerValues.lean#L70). Scope and non-claims: module classification above.

```lean
theorem qm31_sample_total (b : DigestBytes) :
    aspis_r1_cost_probe.sampler.qm31_sample b = .ok (raw4 (digits4 b))
```

`qm31_sample_canon` — [AspisDigSamplerValues.lean:78](../lean/refine/AspisDigSamplerValues.lean#L78). Scope and non-claims: module classification above.

```lean
theorem qm31_sample_canon (s : State) : CanonQM31 (raw4 (digits4 (bytesOf s)))
```

`qm31_sample_model` — [AspisDigSamplerValues.lean:86](../lean/refine/AspisDigSamplerValues.lean#L86). Scope and non-claims: module classification above.

```lean
theorem qm31_sample_model (s : State) :
    absQM31 (raw4 (digits4 (bytesOf s))) = R0P.SemSource.qm31Sample s
```

`qm31_sample_refines` — [AspisDigSamplerValues.lean:98](../lean/refine/AspisDigSamplerValues.lean#L98). Scope and non-claims: module classification above.

```lean
theorem qm31_sample_refines (s : State) :
    ∃ q, aspis_r1_cost_probe.sampler.qm31_sample (bytesOf s) = .ok q ∧
      CanonQM31 q ∧ absQM31 q = R0P.SemSource.qm31Sample s
```

`ordinary_sample_model` — [AspisDigSamplerValues.lean:103](../lean/refine/AspisDigSamplerValues.lean#L103). Scope and non-claims: module classification above.

```lean
theorem ordinary_sample_model (s : State) :
    (do let q ← aspis_r1_cost_probe.sampler.ordinary_sample (bytesOf s)
        Result.ok (absE q)) = .ok (R0C.ModuloField.ordinary s)
```

`scalar_k_model` — [AspisDigScalarValues.lean:11](../lean/refine/AspisDigScalarValues.lean#L11). Scope and non-claims: module classification above.

```lean
theorem scalar_k_model (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) :
    let a := H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf))
    (do let (q,t) ← aspis_r1_cost_probe.transcript.Transcript.scalar_k
          (dig H) ⟨bytesOf s, ()⟩ row payload
        Result.ok (absQM31 q,t)) =
      .ok (R0P.SemSource.qm31Sample (step H a).1, (⟨bytesOf (step H a).2,()⟩ : T))
```

`scalar_ordinary_model` — [AspisDigScalarValues.lean:28](../lean/refine/AspisDigScalarValues.lean#L28). Scope and non-claims: module classification above.

```lean
theorem scalar_ordinary_model (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) :
    let a := H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf))
    (do let (q,t) ← aspis_r1_cost_probe.transcript.Transcript.scalar
          (dig H) ⟨bytesOf s, ()⟩ row payload false
        Result.ok (absE q,t)) =
      .ok (R0C.ModuloField.ordinary (step H a).1, (⟨bytesOf (step H a).2,()⟩ : T))
```

`digit_value` — [AspisDigCarry.lean:16](../lean/refine/AspisDigCarry.lean#L16). Scope and non-claims: module classification above.

```lean
theorem digit_value (d c : U32) : (digit d c).val = (d.val+c.val)%P
```

`next_value` — [AspisDigCarry.lean:25](../lean/refine/AspisDigCarry.lean#L25). Scope and non-claims: module classification above.

```lean
theorem next_value (d c : U32) : (next d c).val = (d.val+c.val)/P
```

`digit_bound` — [AspisDigCarry.lean:39](../lean/refine/AspisDigCarry.lean#L39). Scope and non-claims: module classification above.

```lean
theorem digit_bound (d c : U32) : (digit d c).val < P
```

`step_equation` — [AspisDigCarry.lean:42](../lean/refine/AspisDigCarry.lean#L42). Scope and non-claims: module classification above.

```lean
theorem step_equation (d c : U32) : d.val+c.val = (digit d c).val+P*(next d c).val
```

`body` — [AspisDigCarry.lean:51](../lean/refine/AspisDigCarry.lean#L51). Scope and non-claims: module classification above.

```lean
theorem body (a : Words) (c : U32) (i : Usize) (hi : i.val < 8) :
    aspis_r1_cost_probe.sampler.add_small_base_p_loop.body a c i =
      .ok (.cont (Array.from (a.val.set i.val (digit (SamplerDecode.limb a ⟨i.val,hi⟩) c)) (by simp),
        next (SamplerDecode.limb a ⟨i.val,hi⟩) c, Usize.wrapping_add i 1#usize))
```

`loop_carry` — [AspisDigCarry.lean:66](../lean/refine/AspisDigCarry.lean#L66). Scope and non-claims: module classification above.

```lean
theorem loop_carry (n : Nat) (i : Usize) (h : i.val+n=8) (a : Words) (c : U32) :
    aspis_r1_cost_probe.sampler.add_small_base_p_loop a c i =
      .ok (carry n i.val a c)
```

`value_set` — [AspisDigCarry.lean:95](../lean/refine/AspisDigCarry.lean#L95). Scope and non-claims: module classification above.

```lean
theorem value_set (xs : List U32) (i : Nat) (hi : i < xs.length) (w : U32) :
    value (xs.set i w) + xs[i].val * P^i = value xs + w.val*P^i
```

`carry_equation` — [AspisDigCarry.lean:107](../lean/refine/AspisDigCarry.lean#L107). Scope and non-claims: module classification above.

```lean
theorem carry_equation (n i : Nat) (h : i+n=8) (a : Words) (c : U32) :
    rank (carry n i a c).1 + (carry n i a c).2.val*P^8 = rank a+c.val*P^i
```

`carry_canon` — [AspisDigCarryRank.lean:10](../lean/refine/AspisDigCarryRank.lean#L10). Scope and non-claims: module classification above.

```lean
theorem carry_canon (n i : Nat) (h : i+n ≤ 8) (a : Words) (c : U32) (ha : Canon a) :
    Canon (carry n i a c).1
```

`value_ofFn` — [AspisDigCarryRank.lean:27](../lean/refine/AspisDigCarryRank.lean#L27). Scope and non-claims: module classification above.

```lean
theorem value_ofFn {n : Nat} (w : Fin n → U32) :
    value (List.ofFn w) = ∑ j : Fin n, (w j).val * P^j.val
```

`list_of_limbs` — [AspisDigCarryRank.lean:40](../lean/refine/AspisDigCarryRank.lean#L40). Scope and non-claims: module classification above.

```lean
theorem list_of_limbs (a : Words) : List.ofFn (SamplerDecode.limb a) = a.val
```

`rank_equiv` — [AspisDigCarryRank.lean:47](../lean/refine/AspisDigCarryRank.lean#L47). Scope and non-claims: module classification above.

```lean
theorem rank_equiv (a : Words) (ha : Canon a) :
    (finFunctionFinEquiv (fun j : Fin 8 => (⟨(SamplerDecode.limb a j).val,ha j⟩ : Fin P))).val =
      rank a
```

`rank_bound` — [AspisDigCarryRank.lean:54](../lean/refine/AspisDigCarryRank.lean#L54). Scope and non-claims: module classification above.

```lean
theorem rank_bound (a : Words) (ha : Canon a) : rank a < P^8
```

`add_total` — [AspisDigCarryRank.lean:60](../lean/refine/AspisDigCarryRank.lean#L60). Scope and non-claims: module classification above.

```lean
theorem add_total (a : Words) (c : U32) :
    aspis_r1_cost_probe.sampler.add_small_base_p a c =
      .ok ((carry 8 0 a c).2 != 0#u32, (carry 8 0 a c).1)
```

`add_rank` — [AspisDigCarryRank.lean:67](../lean/refine/AspisDigCarryRank.lean#L67). Scope and non-claims: module classification above.

```lean
theorem add_rank (a : Words) (c : U32) :
    rank (carry 8 0 a c).1 + (carry 8 0 a c).2.val * P^8 = rank a+c.val
```

`decode8_rank` — [AspisDigCarryRank.lean:71](../lean/refine/AspisDigCarryRank.lean#L71). Scope and non-claims: module classification above.

```lean
theorem decode8_rank (a : Words) (ha : Canon a) :
    absE ⟨SamplerDecode.canonQ (SamplerDecode.lowQ a), SamplerDecode.canonQ (SamplerDecode.highQ a)⟩ =
      R0C.ModuloField.fieldRank ⟨rank a,rank_bound a ha⟩
```

`rank_of_decode` — [AspisDigCarryRank.lean:84](../lean/refine/AspisDigCarryRank.lean#L84). Scope and non-claims: module classification above.

```lean
theorem rank_of_decode (a : Words) (ha : Canon a) (x : Fin (P^8))
    (he : absE ⟨SamplerDecode.canonQ (SamplerDecode.lowQ a),
      SamplerDecode.canonQ (SamplerDecode.highQ a)⟩ = R0C.ModuloField.fieldRank x) :
    rank a = x.val
```

`digits8_canon` — [AspisDigCarryRank.lean:91](../lean/refine/AspisDigCarryRank.lean#L91). Scope and non-claims: module classification above.

```lean
theorem digits8_canon (s : AspisV8R19.SourceDuplexStep.State) : Canon (SamplerValues.digits8 (bytesOf s))
```

`digits8_rank` — [AspisDigCarryRank.lean:96](../lean/refine/AspisDigCarryRank.lean#L96). Scope and non-claims: module classification above.

```lean
theorem digits8_rank (s : AspisV8R19.SourceDuplexStep.State) :
    rank (SamplerValues.digits8 (bytesOf s)) = (R0C.ModuloField.blockRank s).val % P^8
```

`add_division` — [AspisDigCarryRank.lean:112](../lean/refine/AspisDigCarryRank.lean#L112). Scope and non-claims: module classification above.

```lean
theorem add_division (a : Words) (c : U32) (ha : Canon a) :
    rank (carry 8 0 a c).1 = (rank a+c.val)%P^8 ∧
    (carry 8 0 a c).2.val = (rank a+c.val)/P^8
```

`low_word_of_rank_lt` — [AspisDigGamma.lean:10](../lean/refine/AspisDigGamma.lean#L10). Scope and non-claims: module classification above.

```lean
theorem low_word_of_rank_lt (a : Words) (hb : prefixValue a 8 < B) :
    (SamplerDecode.limb a 0).val = prefixValue a 8
```

`block_bound` — [AspisDigGamma.lean:28](../lean/refine/AspisDigGamma.lean#L28). Scope and non-claims: module classification above.

```lean
theorem block_bound (s : State) : (R0C.ModuloField.blockRank s).val < 2^256
```

`quotient_value` — [AspisDigGamma.lean:31](../lean/refine/AspisDigGamma.lean#L31). Scope and non-claims: module classification above.

```lean
theorem quotient_value (s : State) :
    (SamplerDecode.limb (SamplerValues.remaining (bytesOf s)) 0).val =
      (R0C.ModuloField.blockRank s).val / P^8
```

`finish_total` — [AspisDigGamma.lean:53](../lean/refine/AspisDigGamma.lean#L53). Scope and non-claims: module classification above.

```lean
theorem finish_total (a : Words) (q : U32) : finish a q =
    .ok ⟨SamplerDecode.canonQ (SamplerDecode.lowQ (foldDigits a q)),
      SamplerDecode.canonQ (SamplerDecode.highQ (foldDigits a q))⟩
```

`gamma_total` — [AspisDigGamma.lean:70](../lean/refine/AspisDigGamma.lean#L70). Scope and non-claims: module classification above.

```lean
theorem gamma_total (b : DigestBytes) :
    aspis_r1_cost_probe.sampler.gamma_sample b =
      .ok ⟨SamplerDecode.canonQ (SamplerDecode.lowQ (gammaDigits b)),
        SamplerDecode.canonQ (SamplerDecode.highQ (gammaDigits b))⟩
```

`gamma_digits_canon` — [AspisDigGamma.lean:78](../lean/refine/AspisDigGamma.lean#L78). Scope and non-claims: module classification above.

```lean
theorem gamma_digits_canon (b : DigestBytes) (h : Canon (SamplerValues.digits8 b)) :
    Canon (gammaDigits b)
```

`folded_rank` — [AspisDigGamma.lean:87](../lean/refine/AspisDigGamma.lean#L87). Scope and non-claims: module classification above.

```lean
theorem folded_rank (n d q r c r2 : Nat) (hn : n=q*P^8+d)
    (hd : d<P^8) (hq : q<257) (hr : r<P^8)
    (hadd : r+c*P^8=d+q+1) (hr2 : r2=(r+1)%P^8) :
    (if c=0 then r else r2) = n%(P^8-1)+1
```

`fold_digits_rank` — [AspisDigGamma.lean:95](../lean/refine/AspisDigGamma.lean#L95). Scope and non-claims: module classification above.

```lean
theorem fold_digits_rank (a : Words) (q : U32) (ca : Canon a) (bq : q.val<257) :
    rank (foldDigits a q) = (q.val*P^8+rank a)%(P^8-1)+1
```

`fold_digits_join` — [AspisDigGamma.lean:125](../lean/refine/AspisDigGamma.lean#L125). Scope and non-claims: module classification above.

```lean
theorem fold_digits_join (a : Words) (q : U32) (n : Nat) (ca : Canon a)
    (hq : q.val=n/P^8) (ha : rank a=n%P^8) (hn : n<2^256) :
    rank (foldDigits a q) = n%(P^8-1)+1
```

`gamma_digits_rank` — [AspisDigGamma.lean:132](../lean/refine/AspisDigGamma.lean#L132). Scope and non-claims: module classification above.

```lean
theorem gamma_digits_rank (s : State) : rank (gammaDigits (bytesOf s)) =
    (R0C.ModuloField.blockRank s).val % (P^8-1)+1
```

`gamma_sample_model` — [AspisDigGamma.lean:139](../lean/refine/AspisDigGamma.lean#L139). Scope and non-claims: module classification above.

```lean
theorem gamma_sample_model (s : State) :
    (do let q ← aspis_r1_cost_probe.sampler.gamma_sample (bytesOf s)
        Result.ok (absE q)) = .ok (R0C.ModuloField.gamma s)
```

`scalar_gamma_model` — [AspisDigScalarModel.lean:10](../lean/refine/AspisDigScalarModel.lean#L10). Scope and non-claims: module classification above.

```lean
theorem scalar_gamma_model (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) :
    let a := H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf))
    (do let (q,t) ← aspis_r1_cost_probe.transcript.Transcript.scalar
          (dig H) ⟨bytesOf s, ()⟩ row payload true
        Result.ok (absE q,t)) =
      .ok (R0C.ModuloField.gamma (step H a).1, (⟨bytesOf (step H a).2,()⟩ : T))
```

`scalar_model` — [AspisDigScalarModel.lean:33](../lean/refine/AspisDigScalarModel.lean#L33). Scope and non-claims: module classification above.

```lean
theorem scalar_model (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) (nonzero : Bool) :
    let a := H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf))
    (do let (q,t) ← aspis_r1_cost_probe.transcript.Transcript.scalar
          (dig H) ⟨bytesOf s, ()⟩ row payload nonzero
        Result.ok (absE q,t)) =
      .ok ((if nonzero then R0C.ModuloField.gamma (step H a).1
        else R0C.ModuloField.ordinary (step H a).1), (⟨bytesOf (step H a).2,()⟩ : T))
```

`contains` — [AspisDigQueryScan.lean:16](../lean/refine/AspisDigQueryScan.lean#L16). Scope and non-claims: module classification above.

```lean
theorem contains (xs : List U32) (x : U32) :
    List.anyM (core.cmp.PartialEqU32.eq x) xs = .ok (decide (x ∈ xs))
```

`slice_contains` — [AspisDigQueryScan.lean:24](../lean/refine/AspisDigQueryScan.lean#L24). Scope and non-claims: module classification above.

```lean
theorem slice_contains (s : Slice U32) (x : U32) :
    core.slice.Slice.contains core.cmp.PartialEqU32 s x = .ok (decide (x ∈ s.val))
```

`accepted_length` — [AspisDigQueryScan.lean:28](../lean/refine/AspisDigQueryScan.lean#L28). Scope and non-claims: module classification above.

```lean
theorem accepted_length (s : S) (h : Invariant s) : (accepted s).length=s.accepted_len.val
```

`accepted_prefix` — [AspisDigQueryScan.lean:32](../lean/refine/AspisDigQueryScan.lean#L32). Scope and non-claims: module classification above.

```lean
theorem accepted_prefix (s : S) (h : Invariant s) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U32)) s.accepted
      { «end» := s.accepted_len } =
    .ok (Slice.from (accepted s) (by
      rw [accepted_length s h]
      have hh := s.accepted_len.hBounds
      scalar_tac))
```

`val_mem` — [AspisDigQueryScan.lean:48](../lean/refine/AspisDigQueryScan.lean#L48). Scope and non-claims: module classification above.

```lean
theorem val_mem (xs : List U32) (x : U32) : x.val ∈ xs.map UScalar.val ↔ x ∈ xs
```

`take_set_push` — [AspisDigQueryScan.lean:56](../lean/refine/AspisDigQueryScan.lean#L56). Scope and non-claims: module classification above.

```lean
theorem take_set_push (xs : List U32) (i : Nat) (hi : i<xs.length) (w : U32) :
    (xs.set i w).take (i+1) = xs.take i ++ [w]
```

`next_invariant` — [AspisDigQueryScan.lean:70](../lean/refine/AspisDigQueryScan.lean#L70). Scope and non-claims: module classification above.

```lean
theorem next_invariant (s : S) (w : U32) (h : Invariant s)
    (hc : s.accepted_len.val ≠ 22) (hd : s.draws.val ≠ 64) : Invariant (nextScan s w)
```

`next_abs` — [AspisDigQueryScan.lean:79](../lean/refine/AspisDigQueryScan.lean#L79). Scope and non-claims: module classification above.

```lean
theorem next_abs (s : S) (w : U32) (h : Invariant s)
    (hc : s.accepted_len.val ≠ 22) (hd : s.draws.val ≠ 64) :
    absScan (nextScan s w) =
      ⟨AspisV8R19.Q22WordScan.keep (absScan s).accepted w.val, (absScan s).draws+1⟩
```

`body_next` — [AspisDigQueryScan.lean:104](../lean/refine/AspisDigQueryScan.lean#L104). Scope and non-claims: module classification above.

```lean
theorem body_next (s : S) (ws : SamplerDivision.Words) (i : Usize) (hi : i.val<8)
    (h : Invariant s) (hc : s.accepted_len.val ≠22) (hd : s.draws.val ≠64) :
    aspis_core.r0_transcript.QueryScan.scan_loop.body ws s i =
      .ok (.cont (nextScan s (SamplerDecode.limb ws ⟨i.val,hi⟩), Usize.wrapping_add i 1#usize))
```

`body_stop` — [AspisDigQueryScan.lean:129](../lean/refine/AspisDigQueryScan.lean#L129). Scope and non-claims: module classification above.

```lean
theorem body_stop (s : S) (ws : SamplerDivision.Words) (i : Usize) (hi : i.val<8)
    (hstop : s.accepted_len=22#usize ∨ s.draws=64#usize) :
    aspis_core.r0_transcript.QueryScan.scan_loop.body ws s i = .ok (.done (true,s))
```

`abs_accepted_length` — [AspisDigQueryLoop.lean:8](../lean/refine/AspisDigQueryLoop.lean#L8). Scope and non-claims: module classification above.

```lean
theorem abs_accepted_length (s : S) (h : Invariant s) :
    (absScan s).accepted.length = s.accepted_len.val
```

`loop_refines` — [AspisDigQueryLoop.lean:14](../lean/refine/AspisDigQueryLoop.lean#L14). Scope and non-claims: module classification above.

```lean
theorem loop_refines (n : Nat) (ws : SamplerDivision.Words) (s : S) (i : Usize)
    (hi : i.val+n=8) (h : Invariant s) :
    ∃ (stop : Bool) (out : S),
      aspis_core.r0_transcript.QueryScan.scan_loop s ws i = .ok (stop,out) ∧
      Invariant out ∧
      (absScan out,stop) = Q22WordScan.scan (absScan s) ((ws.val.drop i.val).map UScalar.val)
```

`initial_invariant` — [AspisDigQueryLoop.lean:69](../lean/refine/AspisDigQueryLoop.lean#L69). Scope and non-claims: module classification above.

```lean
theorem initial_invariant : Invariant initial
```

`initial_abs` — [AspisDigQueryLoop.lean:72](../lean/refine/AspisDigQueryLoop.lean#L72). Scope and non-claims: module classification above.

```lean
theorem initial_abs : absScan initial = ⟨[],0⟩
```

`default_initial` — [AspisDigQueryLoop.lean:74](../lean/refine/AspisDigQueryLoop.lean#L74). Scope and non-claims: module classification above.

```lean
theorem default_initial : aspis_core.r0_transcript.QueryScan.Insts.CoreDefaultDefault.default =
    .ok initial
```

`initial_loop_refines` — [AspisDigQueryLoop.lean:82](../lean/refine/AspisDigQueryLoop.lean#L82). Scope and non-claims: module classification above.

```lean
theorem initial_loop_refines (ws : SamplerDivision.Words) :
    ∃ (stop : Bool) (out : S),
      aspis_core.r0_transcript.QueryScan.scan_loop initial ws 0#usize = .ok (stop,out) ∧
      Invariant out ∧
      (absScan out,stop) = Q22WordScan.scan ⟨[],0⟩ (ws.val.map UScalar.val)
```

`finish_refines` — [AspisDigQueryLoop.lean:98](../lean/refine/AspisDigQueryLoop.lean#L98). Scope and non-claims: module classification above.

```lean
theorem finish_refines (s : S) (h : Invariant s) :
    (do let r ← aspis_core.r0_transcript.QueryScan.finish s
        Result.ok (finishValue r)) = .ok (some (Q22WordScan.finish (absScan s)))
```

Status: target not yet established.

## Round 5

Base: 641798c93b3, pinned Rust 3df10bfced17. Read /Users/dominic/ZK/AGENTS.md
completely; environment check passed and both verifier emission SHA256 hashes
match the pin. Existing round-4 proof objects are reused, not replayed.
Every new compile uses the verifier path with this lane overlay first, one
8-GiB scope at a time, MemoryHigh 6 GiB, MemorySwapMax 0, Lean 4.36.0-rc2
`-j1 -M7000 -DElab.async=false`; HOLD checked before each launch.
Exact commands, source SHA256/revision, exits, wall, peak RSS, swap,
limits, admission reservations and complete axioms output (including failed
attempt diagnostics) are in P0-DIG-R5-COMPILES.json.

### Array map contract

`contracts/CoreArraySliceOps_arrayMap.lean:23` defines the Prop-valued
`AspisContracts.CoreArraySliceOps.arrayMap` INSIDE namespace AspisX1 using
`core.array.Array.map` exactly as emitted. It equates the returned list to
`mapList`, which sequentially calls FnMut, passes its updated closure to the
next element, preserves output order, and propagates closure aborts. No
closure abort implies no map abort; the final owned closure is discarded.
This is a library contract hypothesis, not a proved Rust refinement or axiom.
The contract ranges over all Type-level element/closure types and all Usize
lengths; no platform-width assumption. There is no hidden query-correctness
premise. It is needed because the emission declares map opaque.

Trust row: CoreArraySliceOps, verifier trust map research 3dbb6b35d88;
the row covers core array/slice operations. Pinned external declaration is
FunsExternal_Template.lean:60, source core/array/mod.rs:609-613.
Inspected actual installed emission toolchain source:
`~/.rustup/toolchains/nightly-2026-09-17-x86_64-unknown-linux-gnu/lib/rustlib/src/rust/library/core/src/array/mod.rs`,
lines 609-616 map delegates to try_map(NeverShortCircuit::wrap_mut_1(f)).0;
650-662 try_map drains the input in order through try_from_fn. This supports
stateful sequential application and no additional abort on these primitive
query types. Reference documentation: https://doc.rust-lang.org/src/core/array/mod.rs.html
(the installed pinned source, rather than changing online line numbers, is
our fidelity evidence). DIG5-map-1: exit 0, wall 2.42 s, peak RSS 2702356 KiB,
swap 0; definitions only, so no theorem axioms audit in this first piece.

### AspisDigQueryCandidates

Source-helper refinement, not a composed security result. `query_words_total` establishes totality on every 32-byte emitted array; `query_words_model` identifies its output with the unchanged model SamplerWords.words 18. All machine-word offsets and increments are proved bounded using round-4 width-generic lemmas. `rank_closure` discharges the block_rank from_fn callback; Aeneas from_fn is implemented, so no new from_fn external contract. `map_stateless` is a generic consequence of the map contract. Hypotheses: arrayMap is the named CoreArraySliceOps library trust boundary; callback equations in the generic helper are discharged by mask_closure at its concrete use. The only external axiom in the audit is core.array.Array.map (CoreArraySliceOps); all other axioms are propext, Classical.choice, Quot.sound. DIG5-candidates-5: exit 0, wall 2.09 s, peak RSS 3108096 KiB, swap 0. No whole query or circle claim in this piece.

`mapList_stateless` — `lean/refine/AspisDigQueryCandidates.lean:16`. Full statement:

```lean
theorem mapList_stateless {T F U : Type} (inst : core.ops.function.FnMut F T U)
    (g : T → U) (f : F) (h : ∀ x, inst.call_mut f x = .ok (g x,f)) (xs : List T) :
    mapList inst xs f = .ok (xs.map g,f)
```

`map_stateless` — `lean/refine/AspisDigQueryCandidates.lean:23`. Full statement:

```lean
theorem map_stateless (contract : arrayMap) {T F U : Type} {N : Usize}
    (inst : core.ops.function.FnMut F T U) (g : T → U) (f : F)
    (h : ∀ x, inst.call_mut f x = .ok (g x,f)) (a : Array T N) :
    core.array.Array.map inst a f = .ok (Array.from (a.val.map g) (by simp))
```

`rank_closure` — `lean/refine/AspisDigQueryCandidates.lean:39`. Full statement:

```lean
theorem rank_closure (b : DigestBytes) (i : Usize) (hi : i.val<8) :
    aspis_core.r0_transcript.block_rank.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut b i =
      .ok (SamplerWords.word b ⟨i.val,hi⟩,b)
```

`block_rank_total` — `lean/refine/AspisDigQueryCandidates.lean:58`. Full statement:

```lean
theorem block_rank_total (b : DigestBytes) :
    aspis_core.r0_transcript.block_rank b = .ok (ranked b)
```

`mask_closure` — `lean/refine/AspisDigQueryCandidates.lean:76`. Full statement:

```lean
theorem mask_closure (w : U32) :
    aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleU32U32.call_mut () w =
      .ok (mask w,())
```

`query_words_total` — `lean/refine/AspisDigQueryCandidates.lean:91`. Full statement:

```lean
theorem query_words_total (contract : arrayMap) (b : DigestBytes) :
    aspis_core.r0_transcript.query_words b = .ok (candidates b)
```

`query_words_model` — `lean/refine/AspisDigQueryCandidates.lean:97`. Full statement:

```lean
theorem query_words_model (s : AspisV8R19.SourceDuplexStep.State) :
    (candidates (bytesOf s)).val.map UScalar.val = AspisV8R19.SamplerWords.words 18 s
```


### AspisDigQueryPairs

Source-to-model loop refinement. scan_model composes the candidate and scanner proofs. loop_model proves equality of finish value and exact continuation state with the existing Q22SamplerProgram.loopRun; it makes no equality claim for the eager/lazy oracle logs. Hypotheses: named arrayMap library contract; private-state Invariant, index+fuel=8 and draws=8*index are loop induction preconditions, discharged by Default at the full-call use. No oracle restriction or platform width hypothesis. The only external axiom is core.array.Array.map / CoreArraySliceOps. DIG5-pairs-3: exit 0, wall 3.45 s, peak RSS 4162172 KiB, swap 0.

`next_some` — `lean/refine/AspisDigQueryPairs.lean:19`. Full statement:

```lean
theorem next_some (i : Usize) (hi : i.val<8) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start:=i, «end»:=8#usize} =
      .ok (some i, {start:=Usize.wrapping_add i 1#usize, «end»:=8#usize})
```

`next_none` — `lean/refine/AspisDigQueryPairs.lean:38`. Full statement:

```lean
theorem next_none (i : Usize) (hi : i.val=8) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      {start:=i, «end»:=8#usize} =
      .ok (none, {start:=i, «end»:=8#usize})
```

`index_blocks` — `lean/refine/AspisDigQueryPairs.lean:57`. Full statement:

```lean
theorem index_blocks (H : Oracle) (a : State) (i : Usize) (hi : i.val<8) :
    Array.index_usize (blocks H a) i =
      .ok (bytesOf (step H (Transcript.queryStates H a i.val)).1)
```

`index_advances` — `lean/refine/AspisDigQueryPairs.lean:64`. Full statement:

```lean
theorem index_advances (H : Oracle) (a : State) (i : Usize) (hi : i.val<8) :
    Array.index_usize (advances H a) i =
      .ok (bytesOf (Transcript.queryStates H a (i.val+1)))
```

`scan_model` — `lean/refine/AspisDigQueryPairs.lean:71`. Full statement:

```lean
theorem scan_model (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (s : S) (h : Invariant s) (b : State) :
    ∃ stop out, aspis_core.r0_transcript.QueryScan.scan s (bytesOf b) = .ok (stop,out) ∧
      Invariant out ∧ (absScan out,stop) = Q22WordScan.scan (absScan s) (SamplerWords.words 18 b)
```

`loop_model` — `lean/refine/AspisDigQueryPairs.lean:83`. Full statement:

```lean
theorem loop_model (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (a : State) (n : Nat) (i : Usize) (s : S)
    (hi : i.val+n=8) (hs : Invariant s) (hd : (absScan s).draws=8*i.val) :
    ∃ out st,
      aspis_core.r0_transcript.queries_from_pairs_loop
        {start:=i, «end»:=8#usize} (blocks H a) (advances H a) s
          (bytesOf (Transcript.queryStates H a 8)) = .ok (out,bytesOf st) ∧
      Invariant out ∧
      (Q22WordScan.finish (absScan out),st) =
        (Q22SamplerProgram.loopRun H n (Transcript.queryStates H a i.val) (absScan s)).2
```


### AspisDigQueriesModel

Full Transcript.queries value refinement under dig H, transferred to SolanaDigest under RuntimeSha256Value.digest H. queries_model has only the named arrayMap contract and row.val<96 caller bound; the latter discharges the label no-wrap fact. H is arbitrary. pairs_model discharges all private scanner invariants and fuel/index/draw premises from Default; no scanner-correctness premise remains. The existential r is constrained by finishValue r = some modelResult: successful index lists agree exactly, and the model exhaustion count agrees with the emitted QuerySampleError. queryFinishValue makes the public wrapper mapping explicit: success installs the model continuation state; exhaustion returns Transcript and keeps the absorbed state. The existential st is equated to the model continuation, not an assumption. This is value refinement, not ordered-log equality to the lazy challenge model: emitted wrapper always issues all 17 calls (round-2 queries_byte_behavior), and this difference remains a downstream oracle-log transport obligation. Model eval/challenge equality is the existing challenge_exact theorem; challengeRun is unchanged. External axioms: core.array.Array.map / CoreArraySliceOps; deployed theorem additionally solana_hash.Hash / SdkTypeModels, hashv / RuntimeSha256Value and Hash.to_bytes / SdkTypeModels (composed under RuntimeSha256Value.digest). All remaining axioms are the accepted three. DIG5-queries-3: exit 0, wall 4.77 s, peak RSS 4146752 KiB, swap 0. No circle or security claim.

`finish_exact` — `lean/refine/AspisDigQueriesModel.lean:17`. Full statement:

```lean
theorem finish_exact (s : S) (h : Invariant s) :
    ∃ r, aspis_core.r0_transcript.QueryScan.finish s = .ok r ∧
      finishValue r = some (Q22WordScan.finish (absScan s))
```

`pairs_model` — `lean/refine/AspisDigQueriesModel.lean:26`. Full statement:

```lean
theorem pairs_model (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (a : State) :
    ∃ r st,
      aspis_core.r0_transcript.queries_from_pairs (blocks H a) (advances H a) =
        .ok (pairFinish r (bytesOf st)) ∧
      finishValue r = some (Q22SamplerProgram.challengeRun H a).2.1 ∧
      st = (Q22SamplerProgram.challengeRun H a).2.2
```

`queriesFinish_exact` — `lean/refine/AspisDigQueriesModel.lean:59`. Full statement:

```lean
theorem queriesFinish_exact (a st : DigestBytes) (bs xs : Array DigestBytes 8#usize)
    (r : core.result.Result Indices QueryError)
    (hr : aspis_core.r0_transcript.queries_from_pairs bs xs = .ok (pairFinish r st)) :
    queriesFinish ⟨a,()⟩ bs xs = .ok (queryFinishValue a r st)
```

`queries_model` — `lean/refine/AspisDigQueriesModel.lean:91`. Full statement:

```lean
theorem queries_model (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (s : State) (row : U8) (bounded : row.val<96) (payload : Slice U8) :
    let a
```

`queries_deployed_model` — `lean/refine/AspisDigQueriesModel.lean:109`. Full statement:

```lean
theorem queries_deployed_model (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (s : State) (row : U8) (bounded : row.val<96) (payload : Slice U8) :
    let a
```


### AspisDigCircleMap

Source-to-model refinement of secure_ood_circle_point_from_parameter on the entire canonical field domain. The singular branch returns SingularParameter, followed by the CM31-subfield branch; regular output coordinates equal the unchanged SamplerCirclePolicy.point rational map. Canonical output closure is proved. All five field facts are imported discharged P0-ABS theorems, never new contract hypotheses. The only hypotheses are canonical representation and the explicitly split singular/non-singular domains; ood_model covers both branches with no denominator assumption. The canonicality premise is discharged for all digest blocks by qm31_sample_refines downstream. Axioms: only propext, Classical.choice, Quot.sound. DIG5-circle-map-1 identified a missing dependency search path, not a proof failure; from DIG5-circle-map-2 onward the path includes the read-only p0/abs/objs before the lead environment, exactly as round 4. DIG5-circle-map-4: exit 0, wall 11.94 s, peak RSS 4156896 KiB, swap 0. No complete sampler or wrapper claim in this piece.

`cm_zero_iff` — `lean/refine/AspisDigCircleMap.lean:19`. Full statement:

```lean
theorem cm_zero_iff (x : aspis_core.field.CM31) (hx : CanonCM31 x) :
    x = aspis_core.field.CM31.ZERO ↔ absCM31 x=0
```

`cm_eq` — `lean/refine/AspisDigCircleMap.lean:31`. Full statement:

```lean
theorem cm_eq (x y : aspis_core.field.CM31) :
    aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq x y = .ok (decide (x=y))
```

`parameter_singular` — `lean/refine/AspisDigCircleMap.lean:39`. Full statement:

```lean
theorem parameter_singular (t : CircleK) (ht : CanonQM31 t)
    (hd : 1+absQM31 t^2=0) :
    aspis_core.circle.secure_circle_point_from_parameter t = .ok (.Err .SingularParameter)
```

`parameter_regular` — `lean/refine/AspisDigCircleMap.lean:48`. Full statement:

```lean
theorem parameter_regular (t : CircleK) (ht : CanonQM31 t)
    (hd : 1+absQM31 t^2≠0) :
    ∃ p, aspis_core.circle.secure_circle_point_from_parameter t = .ok (.Ok p) ∧
      CanonPoint p ∧ absPoint p=point (absQM31 t)
```

`ood_model` — `lean/refine/AspisDigCircleMap.lean:75`. Full statement:

```lean
theorem ood_model (t : CircleK) (ht : CanonQM31 t) :
    ∃ r, aspis_core.circle.secure_ood_circle_point_from_parameter t = .ok r ∧
      mapValue r = pureMap (absQM31 t) ∧
      (∀ p, r=.Ok p → CanonPoint p)
```


### Additional circle external: unwrap_or_else

`contracts/CoreOptionResultCombinators_unwrapOrElse.lean:11` defines
`AspisContracts.CoreOptionResultCombinators.unwrapOrElse : Prop`, inside
AspisX1 with exactly the emitted unqualified item name. Full contract:
for every Type-level T, E, F, FnOnce instance inst, Result r and closure f,
`core.result.Result.unwrap_or_else inst r f = match r with | .Ok x => .ok x | .Err e => inst.call_once f e`.
This is a named library hypothesis, never an axiom. It contains neither
circle correctness nor a callback success assumption; callbacks may abort.
New trust boundary finding: unlike the implemented map/map_err helpers,
this combinator is opaque in the pinned emission and needs this explicit
contract. Trust row text: `core::result::{core::result::Result<T, E>}::unwrap_or_else`,
function, std, `CoreOptionResultCombinators (HM-C)`, caller sampler.rs:145,
verifier map research 3dbb6b35d88. Inspected installed pinned nightly source
`library/core/src/result.rs:1613-1623`: the Ok arm returns t, Err calls op(e).
DIG5-unwrap-1: exit 0, wall 2.78 s, peak RSS 2712660 KiB, swap 0;
no theorem audit for this definitions-only piece.

### AspisDigCircleSampler

Complete one-block circle sampler value refinement on every model State and either CircleRow. circle_sample_model returns a canonical emitted point whose embedded wide-field coordinate pair equals selectedSample row s.val; selectedSample selects the existing unchanged R0P.SemSource.circleSample0/1. ood_good and ood_rejected split the canonical domain; fallback_model proves that both concrete fallback parameters succeed and equal the existing distinct fallback rational points, so the identity fallback in the emitted helper is unreachable here. The only sampler hypothesis is the named CoreOptionResultCombinators.unwrapOrElse library contract, justified in the preceding section. No field, inverse, canonicality, nonzero, or sampler-correctness hypothesis remains at circle_sample_model. Modulo by 2 is proved width generically, without PlatformWord64. Axioms: only the three logical axioms plus pinned core.result.Result.unwrap_or_else / CoreOptionResultCombinators for sample_model and circle_sample_model; fallback and field map helpers use only the three. DIG5-circle-sampler-7: exit 0, wall 4.87 s, peak RSS 4157004 KiB, swap 0. Semantic wrapper and deployment transfer are the next piece.

`ood_good` — `lean/refine/AspisDigCircleSampler.lean:14`. Full statement:

```lean
theorem ood_good (t : CircleK) (ht : CanonQM31 t) (hi : (absQM31 t).im≠0) :
    ∃ p, aspis_core.circle.secure_ood_circle_point_from_parameter t = .ok (.Ok p) ∧
      CanonPoint p ∧ absPoint p=point (absQM31 t)
```

`ood_rejected` — `lean/refine/AspisDigCircleSampler.lean:23`. Full statement:

```lean
theorem ood_rejected (t : CircleK) (ht : CanonQM31 t) (hi : (absQM31 t).im=0) :
    ∃ e, aspis_core.circle.secure_ood_circle_point_from_parameter t = .ok (.Err e)
```

`fallback_parameter` — `lean/refine/AspisDigCircleSampler.lean:41`. Full statement:

```lean
theorem fallback_parameter (row : Row) :
    CanonQM31 (fallbackParameter row) ∧
    absQM31 (fallbackParameter row)=modelParameter row ∧
    (modelParameter row).im≠0
```

`fallback_model` — `lean/refine/AspisDigCircleSampler.lean:49`. Full statement:

```lean
theorem fallback_model (row : Row) :
    ∃ p, aspis_core.transcript.circle_fallback_point (rowIndex row) = .ok p ∧
      CanonPoint p ∧ absPoint p=point (modelParameter row)
```

`sample_model` — `lean/refine/AspisDigCircleSampler.lean:75`. Full statement:

```lean
theorem sample_model (contract : AspisContracts.CoreOptionResultCombinators.unwrapOrElse) (s : State) (row : Row) :
    ∃ p, aspis_r1_cost_probe.sampler.circle_sample (bytesOf s) row = .ok p ∧
      CanonPoint p ∧ absPoint p=sampleCoords row (qm31Sample s)
```

`coords_model` — `lean/refine/AspisDigCircleSampler.lean:102`. Full statement:

```lean
theorem coords_model (row : Row) (s : State) :
    embedPair (sampleCoords row (qm31Sample s)) = (selectedSample row s).val
```

`circle_sample_model` — `lean/refine/AspisDigCircleSampler.lean:109`. Full statement:

```lean
theorem circle_sample_model (contract : AspisContracts.CoreOptionResultCombinators.unwrapOrElse) (s : State) (row : Row) :
    ∃ p, aspis_r1_cost_probe.sampler.circle_sample (bytesOf s) row = .ok p ∧
      CanonPoint p ∧ widePoint p=(selectedSample row s).val
```


### AspisDigCircleSemantic

Whole emitted-domain SemanticTranscript.circle_validated value refinement under dig H, plus transfer to deployed SolanaDigest. The abstract output is exactly the existing R0P circle sampler wide-field coordinate pair, with exact emitted continuation bytes and row state; invalid rows and row-order errors retain the original state and return their precise clean error. No parser-validation or record-length premise is introduced: record.framed is read as given, matching the existing semantic block refinement. Downstream caller obligation remains proving those framed bytes encode the intended model record; this file does not refine the parser. Hypotheses: only CoreOptionResultCombinators.unwrapOrElse for the ideal theorem; deployed transfer additionally RuntimeSha256Value.digest H. circle_rows_no_wrap derives both label and row-increment bounds from the two accepted circle rows and the order check, without platform-width assumptions. All field and canonicality preconditions are discharged by the sampler proof. Axioms: only the accepted three plus pinned unwrap_or_else / CoreOptionResultCombinators; deployed transfer additionally solana_hash.Hash / SdkTypeModels, solana_sha256_hasher.hashv / RuntimeSha256Value, Hash.to_bytes / SdkTypeModels. DIG5-circle-semantic-4: exit 0, wall 7.12 s, peak RSS 4158456 KiB, swap 0. This proves value equality; it does not claim the final verifier security target or eliminate the query eager/lazy log discrepancy.

`circle_rows_no_wrap` — `lean/refine/AspisDigCircleSemantic.lean:19`. Full statement:

```lean
theorem circle_rows_no_wrap (row next : U8)
    (valid : row=25#u8 ∨ row=26#u8) (ordered : row=next) :
    (U8.wrapping_add 160#u8 row).val=160+row.val ∧
      (U8.wrapping_add next 1#u8).val=row.val+1
```

`circle_validated_model` — `lean/refine/AspisDigCircleSemantic.lean:34`. Full statement:

```lean
theorem circle_validated_model
    (contract : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (H : Oracle) (s : State) (next : U8) (record : Record) :
    let self : T
```

`circle_validated_deployed_model` — `lean/refine/AspisDigCircleSemantic.lean:94`. Full statement:

```lean
theorem circle_validated_deployed_model
    (contract : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (s : State) (next : U8) (record : Record) :
    let self : T
```


### AspisDigQueriesEval

Direct whole-wrapper equality to MemoizedProgramLaw.eval H (Q22SamplerProgram.challengeProgram a). This strengthens the consumable interface from the witness-based theorem to a Result equality: queryValue preserves successful index order and the public verifier error; modelQueryValue maps model exhaustion to Transcript and its absorbed-state continuation exactly as the Rust wrapper does. It is a value-only projection of the existing model program; no model is edited and no query-log equality is inferred. Hypotheses are unchanged: CoreArraySliceOps.arrayMap plus row.val<96; deployed adds RuntimeSha256Value.digest H. Axioms are the same as queries_model / queries_deployed_model. DIG5-query-eval-1: exit 0, wall 4.75 s, peak RSS 4146256 KiB, swap 0.

`queries_eval_model` — `lean/refine/AspisDigQueriesEval.lean:21`. Full statement:

```lean
theorem queries_eval_model (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (s : State) (row : U8) (bounded : row.val<96) (payload : Slice U8) :
    let a
```

`queries_eval_deployed_model` — `lean/refine/AspisDigQueriesEval.lean:41`. Full statement:

```lean
theorem queries_eval_deployed_model (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (s : State) (row : U8) (bounded : row.val<96) (payload : Slice U8) :
    let a
```


### Round-5 final validation and handoff

The private `result_of_spec` helper is duplicated locally at
`AspisDigQueryCandidates.lean:10` and `AspisDigQueryPairs.lean:12` to avoid
importing an unrelated parser lane. Its full statement is:

```lean
private theorem result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a
```

It is a generic WP-to-success elimination lemma, proved by all three Result
constructors; hm is a WP hypothesis, discharged by Aeneas library specifications
at every use. It asserts no concrete source correctness itself. Its axioms are
contained in the public consuming theorem audits; no extra axiom occurs.

The mapList definition at contracts/CoreArraySliceOps_arrayMap.lean:12 is the
explicit recursive sequential semantics printed in that file; arrayMap begins
at line 20 (line 23 is its returned-list equation). Trust-row text from
ASPIS-TRUST-ROWS-20261112.md:29-31: core::array::map is already an HM-D member
("Array::map, slice/array PartialEq, slice windows, slice first, RangeFull").
The map lists the query_words caller at r0_transcript.rs:187. The row does not
itself prove this contract; pinned core source inspection above justifies its
standard-library meaning, retained as a named hypothesis.

Final overlay: `lean/refine/AspisDigRound5.lean`, importing round 4, direct
query eval equality, and semantic circle refinement. DIG5-join-1 passed before
the additional direct eval interface was added. DIG5-join-2 is the only final
join of the changed import closure: exit 0, wall 4.95 s, peak RSS 4138748 KiB,
swap 0, 8-GiB MemoryMax and no swap. Its complete commands/hashes/axioms are in
P0-DIG-R5-COMPILES.json. No package-wide replay, Rust/adversarial gate, or
unchanged full regression was run. Existing round-4 dependency objects and
read-only model/emission/Aeneas objects were reused. The source/object hash
snapshot in P0-DIG-R5-DEPENDENCIES.json covers the 57 local modules reachable
from the final overlay; all 57 local source hashes match host sources. The
host lane footprint after the work was 17 MiB, below the 3-GB limit. No source
or model or wallet/key artifact was changed outside the authorized lane files.

Established: exact query candidate words; full Transcript.queries value
(including success order, exhaustion mapping, continuation state) equal to
the unchanged model program's evaluated value; complete canonical circle map
with singular/subfield order; both total row-specific circle samplers; whole
SemanticTranscript.circle_validated value equality including invalid-row and
row-order failures; deployed query and semantic-circle transfers.

Retained hypotheses: standard-library arrayMap and unwrapOrElse contracts;
RuntimeSha256Value.digest H for deployed results; row.val<96 for the generic
Transcript.queries label (all private scanner/field conditions discharged).
No new mathematical or cryptographic assumption, PlatformWord64, field
contract, sorry, or non-emission axiom. All printed axioms are the accepted
logical three and the explicitly listed pinned externals/trust rows.

Remaining blocker: equality of values does not transport the eager emitted
query log to the lazy model query log. The wrapper emits 17 calls even on an
early scanner stop, while the model can issue fewer. The next deliverable is
an ordered-query-log/charge transport theorem or an independently justified
composition consuming the exact eager trace already proved in round 2. The
parser/framed-record correspondence remains a caller-lane obligation. No
100-bit or composed source-security claim is made.

Status: target not yet established.

## Lead review of rounds 3-5 (zk-11, 16 November 2026)

Accepted. The transcript samplers are complete at value level:
- qm31_div_pass, the digit loops, and the QM31, ordinary and gamma samplers;
- scalar_k and both scalar modes;
- the scanner loop, query candidates, and the full Transcript.queries, including continuation and exhaustion;
- both circle samplers and circle_validated;
- transfers to the deployed instance.
Contracts audited:
- CoreArraySliceOps_arrayMap.lean: sequential FnMut application in index order, state threaded, failure propagated, final closure state discarded. This matches core::array::map.
- CoreOptionResultCombinators_unwrapOrElse.lean: Ok x gives x, Err e gives one call_once. This matches Result::unwrap_or_else.
Both are written inside namespace AspisX1, the pattern to follow.
"Transport of the eager query log to the lazy model" is trace transport, which the interface decision (research 839047d2afe) does not require. It stays optional material for S3.
Status: target not yet established.

## Round 6 — verifier transcript schedule (16 November 2026)

Scope: pinned packed two-fold `verify_hooked`, source pin
`3df10bfced17a0b4a4ef65c638c03291e0d46cc5`; base lane/review revisions
`06aca7792f2` and `124d6110767`. Public bytes and every row's message are inputs.
No Rust, emitted Lean, model, parser, public codec, or wallet/key is changed.
The governing `/Users/dominic/ZK/AGENTS.md` was read completely. The host
`p0/env/check_env.sh` passed at start, checking all four pinned emission hashes;
the verifier Funs/Types hashes independently matched the brief. Only the
verifier LEAN_PATH is used, with the existing lane overlay first. No Pool import.

### Message suppliers for msgsOf (source inspection, not codec refinement)

All Rust line references below are at the pin. Emitted line references are
in the pinned verifier `AspisX1/Funs.lean` (sha256
`7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3`).
The deployed chain starts at `verifier.candidate.one_tx.verify_hooked`
(emitted 25340; Rust one_tx.rs:930), then `prepare_packed` (25233;
one_tx.rs:979), then `r1_semantic.verify_unobserved` and
`verifier.Prepared.new` (12373; verifier.rs:89).

| Row / boundary | Byte supplier and emitted consumer | Exact input to absorption / action |
|---|---|---|
| Before row 0 | `r1_semantic.public_transcript` (25100; r1_semantic.rs:101) → `r1_wire.SemanticTranscript.new` (25034; r1_wire.rs:311) | Opaque `public.public_bytes()` input, C1 root from `Prefix.parse`; digest `DOMAIN ‖ 00 ‖ u32le(pubBytes.len) ‖ pubBytes ‖ c1_root`. No public parsing is asserted here. |
| 0 | `r1_wire.begin` (12625; r1_wire.rs:522) → `Prefix.validated_record(0)` (12516) → `semantic_validated` (12590) | Complete record 0, including its tag and length: five zero bytes on parsed inputs. The initial model message supplies C1, not a second copy of its root in the absorb record. |
| 1 | Same `begin`, `validated_record(1)`, `semantic_validated` | Full five-byte empty record 1. |
| 2 | Same `begin`, `validated_record(2)`, `semantic_validated` | Full record 2: tag 1, u32le(32), C2 root. |
| 3–12 | Same `begin`, one `validated_record(row)` call per row | Full five-byte empty record at each row. |
| 13 | Same `begin`, `validated_record(13)` | Full five-byte empty record (mu). |
| 14 | Same `begin`, `validated_record(14)` | Full record 14: tag 3, u32le(32), initial semantic claim. |
| 15–24 | `r1_semantic.semantic_rounds` (23361) → `semantic_round` (23291; r1_semantic.rs:205), `row = 15+round` | `prefix.validated_record(row).framed()`, not its decoded polynomial or payload alone: tag 2, u32le(896), 28 expanded 32-byte field values. Boundary check precedes sampling. |
| 25 | `r1_semantic.verify_finish_unobserved` (23681; r1_semantic.rs:441) → `circle_validated` (22807) | `prefix.validated_record(25).framed()`: tag 4, u32le(3712), 116 expanded field values. Terminal check precedes sampling. |
| 26 | Same `verify_finish_unobserved`, `circle_validated` | Full record 26: tag 5, u32le(928), 29 expanded field values. |
| After row 26 | `verifier.Prepared.new` → `transcript.Transcript.new` (12334; transcript.rs:7) | Opening-domain reseed `openingDomain ‖ variant.tag ‖ state26`. The R33 sampler attaches this reseeded state to row 26's challenge; it does not change that challenge's field value. |
| 27 | `verifier.Prepared.new`, `Transcript.scalar(27,v.y1,true)` | Length frame plus expanded `v.y1` (29 × 32 bytes), gamma sampler. |
| 28 | Same, `scalar(28,&v.inactive.to_le_bytes(),false)` | Length frame plus 32-byte reserialization of parsed inactive E, ordinary sampler. It is not simply an arbitrary borrowed input slice. |
| 29 | Same, `scalar(29,v.round0,false)` | Length frame plus 224-byte first relation round. |
| 30 | `verifier.second_alpha` (11754; verifier.rs:79), two-fold branch | Length frame plus `folded_root ‖ v.round1` (32+224 bytes), ordinary sampler. |
| 31 | `verifier.Prepared.new`, `Transcript.queries(31,v.final_message)` | Length frame plus final message (64 × 32 bytes); eager eight squeeze/advance pairs, index selection; exhaustion rejects. |
| 32 | Same, `Transcript.scalar_k(32,&[])` | Four-byte zero length frame; empty payload. `Prepared.state = t.state` after this advance. |
| 33 | `verifier.candidate.one_tx.final_sumcheck_checks` (10433; one_tx.rs:623), `Transcript.resume(hash,p.state)`, `scalar_k(ROW_CLAIMS,&claims_bytes(claim,rhs2))` | No resume digest. Length frame plus 64 bytes from `claims_bytes` (10236; one_tx.rs:677), first `claim.to_le_bytes()`, then `rhs2.to_le_bytes()`. Equality to `claimsMessage` belongs to P1-CODEC's `claims_bytes_protocol_refines`. |
| 34–39 | `verifier.candidate.one_tx.final_rounds` (10414) → `final_rounds_loop` (10393) → `final_rounds_loop.body` (10326; one_tx.rs:651–664), b=0..5 | Borrow exactly `certificate[64*b .. 64*b+64]`; parse c0 from first 32 and c2 from second 32 before sampling; `scalar_k(34+b,bytes)`. Length frame plus the original 64 bytes, not a reserialization of c0/c2 or c1. |

The compact path is essential: `prepare_packed` calls
`compact.expand_semantic` (4623; compact.rs:148) on
`proof[OFF_SEMANTIC..OFF_Y1]` and `compact.expand_values` (4409) on
`proof[OFF_Y1..OFF_INACTIVE]`, then builds `wide_view`. `Prefix.record`
(12500) returns those expanded records; `validated_record` retains the full
framed record. For rows 0–26 `sample_block_validated` (12536) does NOT append
another four-byte length. For rows 27–39 `Transcript.absorb` DOES prepend
its four-byte payload length. This distinction must be preserved by msgsOf.
No transcript row is absorbed by `finish_relation_round`, `fold_sums`, or the
Merkle verifier. Early failures can prevent subsequent rows; the all-row schedule
is the transcript continuation, not an assertion that every verifier input
reaches row 39.

### Round-6 interfaces and scope audit

`FinalRows.framed` is exactly four little-endian length bytes followed by the
input slice's byte values. `FinalRows.resumed` calls the actual emitted
`Transcript.resume` followed by the actual emitted `Transcript.scalar_k`.
`resumed_final_model` equates the embedded QM31 challenge and the **actual**
returned state's bytes with the existing final-row byte sampler's challenge
and state. It does not manufacture a continuation state from the model result.
`observed` uses the proved 32-byte representation inverse to retain the full
model challenge, including the continuation state.

`state32_saved` identifies the state in prefix 33 with chain row 32's
continuation. The row-33 bridge does not assert that an arbitrary source
`Prepared.state` equals it: the caller must connect its saved state via the
preceding schedule. Neither resume nor this representation map hashes anything.
`row33_rowsR33` uses the supplied-byte equation to the model's derived message;
P1-CODEC and the later arithmetic/message join must discharge that equation.
It does not assume a challenge or transcript equality.

The suffix composition accepts a **causal** payload callback
`Nat → LiteralTranscript.Prefix → Slice U8`. This matters at row 33: the
claims bytes depend on the prefix. Requiring one fixed byte slice to match
`derived33 stored Q` for every arbitrary Q would impose an unjustified
restriction. The messages premise instead compares the two input-byte views
at the very same Q. The bounds `33 ≤ i` and `i+k ≤ 40` are the named final-row
schedule domain. The natural/byte index equality discharges the label and row
counter bounds; no wrapping fact is assumed.

`Operations.row` explicitly lists public initialization, plain duplex rows,
post-row-26 opening reseed, and the query row's eight eager paired reads.
The challenge maps are the existing selected maps already covered by the
rounds 3–5 primitive value refinements. At circle rows the model challenge is
the embedded sampled QM31 parameter; its point view is the existing circle
map, not an assertion that the parameter equals a returned point coordinate.
`Operations.run` takes the causal message function of ProtocolR33 unchanged;
there is no precomputed H-dependent prover or replacement model. The equality
with rowsR33 is an equality of the extracted **operation schedule**, not a
formal equality to the full emitted verify_hooked expression. Its model-only
invalid-constructor totalization is explicitly retained; it is not claimed as
the emitted parser's error behavior.

`ScheduleRun.reify` interprets that explicit schedule using actual Digest32
calls and the 32-byte representation map. One flattened request is represented
as one slice: under dig H, repartitioning slices has no value-level effect.
The interpreter's oversized-request branch is auxiliary and is unreachable for
the selected model's bounded address carrier. Its size proof handles both
standard platform widths; Usize width is not an axiom. No new runtime,
cryptographic, field, parser, arrayMap, or unwrapOrElse contract is introduced
by the round-6 theorems. The only byte-correspondence premises are the explicit
same-input framing equations. No claims codec or public codec is discharged.

For the eventual caller join, the exact partial-domain obligations remain:
`SemanticTranscript.new` rejects public lengths not representable in u32;
semantic rows validate row/order and their framed record before sampling;
semantic boundary/terminal checks can stop the schedule; query exhaustion
rejects before row 32; final-round certificate slicing can abort and either
noncanonical half rejects before its row's absorb. The model's total runner
is not evidence that the source continues past any such failure. These cases
must be split in the caller refinement, not replaced by a blanket successful-
query or successful-parser hypothesis in a security theorem.

### Hypothesis inventory and exact theorem statements

All H parameters are universally quantified; no injectivity, randomness,
freshness, SHA-256, successful-query, accepted-proof, or noncollision premise is
assumed. D and E are decoder/extractor **values**, not correctness hypotheses.
The following are the only propositional premises in new public interfaces:

- `33 ≤ i`, `i < 40`, or `i+k ≤ 40`: the final-row range named in the brief.
- `row.val = i`: the natural/byte indexing correspondence. In the composed
  suffix, `rowByte i` is proved equal to i because i < 40; it is not assumed.
- `m.val = framed payload`: the explicit same-message input interface. It
  does not assert any challenge result. The model's bounded message type also
  carries its existing length bound; no source parser fact is inferred from it.
- `derived33 stored P = .payload m`: the model-side choice of the supplied
  row-33 message. The source claims-bytes/claimsMessage composition is deferred
  exactly as the brief requests; it is not counted as discharged.
- `messages`: that same input-byte correspondence at each row and prefix of
  a final suffix. It is causal, and contains no state/challenge refinement.

`public_init_behavior` has **no** length hypothesis: it proves the successful
frame and the exact `.Err .Public` branch on the entire emitted slice domain.
`Operations.*` and `ScheduleRun.*` have no propositional premises. In particular,
`reify_rename_value` derives slice representability from the selected address
cap and the library's two platform alternatives, with no width axiom or
PlatformWord64 premise. The generic private normalization helpers quantify
functions/data only and assume no concrete implementation result.

The statements below are copied in full from the final sources. The shared
scope exclusions above apply to each: no parser, msgsOf, acceptance, security,
or full verify_hooked control-flow refinement is inferred from a local result.

`final_value` — `lean/refine/AspisDigFinalRows.lean:27`. Model theorem: normalizes the existing final-row sampler into byte coordinates.

```lean
theorem final_value (H : Oracle) (i : Nat) (lo : 33 ≤ i) (hi : i < 40)
    (P : LiteralTranscript.Prefix) (m : SelectedTranscriptParams.Message) :
    (eval H (LiteralByteSampler.samp i P (.payload m)).toProgram).2 =
      let a := H (RawTranscriptFrameBytes.absorb (UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix P)) i m.val)
      (TranscriptView.Value.ordinary (R0P.SemSource.semChal (step H a).1), (step H a).2)
```

`resumed_final_model` — `lean/refine/AspisDigFinalRows.lean:45`. Local emitted-to-model refinement: actual resume/scalar_k challenge and continuation bytes.

```lean
theorem resumed_final_model (H : Oracle) (i : Nat) (lo : 33 ≤ i) (hi : i < 40)
    (row : U8) (hr : row.val = i) (P : LiteralTranscript.Prefix)
    (payload : Slice U8) (m : SelectedTranscriptParams.Message)
    (hm : m.val = framed payload) :
    let s := UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix P)
    (do let (q,t) ← resumed H (bytesOf s) row payload
        Result.ok (TranscriptView.Value.ordinary (algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact q), t.state)) =
      .ok ((eval H (LiteralByteSampler.samp i P (.payload m)).toProgram).2.1,
        bytesOf (eval H (LiteralByteSampler.samp i P (.payload m)).toProgram).2.2)
```

`state_roundtrip` — `lean/refine/AspisDigSchedule.lean:20`. Representation helper: the 32-byte inverse is exact.

```lean
theorem state_roundtrip (s : State) : stateOfBytes (bytesOf s) = s
```

`observed_model` — `lean/refine/AspisDigSchedule.lean:32`. Local emitted-to-model refinement: complete challenge, including actual continuation state.

```lean
theorem observed_model (H : Oracle) (i : Nat) (lo : 33 ≤ i) (hi : i < 40)
    (row : U8) (hr : row.val = i) (P : LiteralTranscript.Prefix)
    (payload : Slice U8) (m : SelectedTranscriptParams.Message)
    (hm : m.val = framed payload) :
    observed H (bytesOf (UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix P))) row payload =
      .ok (eval H (LiteralByteSampler.samp i P (.payload m)).toProgram).2
```

`row33_model` — `lean/refine/AspisDigSchedule.lean:45`. Row-33 specialization of the local emitted-to-model refinement.

```lean
theorem row33_model (H : Oracle) (P : LiteralTranscript.Prefix)
    (payload : Slice U8) (m : SelectedTranscriptParams.Message)
    (hm : m.val = framed payload) :
    observed H (bytesOf (UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix P))) 33#u8 payload =
      .ok (eval H (LiteralByteSampler.samp 33 P (.payload m)).toProgram).2
```

`state32_saved` — `lean/refine/AspisDigSchedule.lean:54`. Model theorem: prefix 33 selects row 32’s continuation state.

```lean
theorem state32_saved (pr : AspisR33.ProtocolR33) (stored : Bytes) (H : Oracle)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 pr stored H pub pf 33)) =
      (eval H (AspisR33.chainR33 pr stored H pub pf 32).toProgram).2.2
```

`row33_rowsR33` — `lean/refine/AspisDigSchedule.lean:66`. Row-33 obligation 3 at the same-input/saved-state interface to rowsR33.

```lean
theorem row33_rowsR33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf : LiteralByteProtocol.Proof) (H : Oracle)
    (P : LiteralTranscript.Prefix) (payload : Slice U8) (m : SelectedTranscriptParams.Message)
    (message : AspisR33.derived33 stored P = .payload m)
    (hm : m.val = framed payload) :
    (do let c ← observed H (bytesOf (UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix P)))
          33#u8 payload
        Result.ok (P.ext (.payload m) c)) =
      .ok (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored pf 1 33 P)).2
```

`scheduledRows_model` — `lean/refine/AspisDigSchedule.lean:95`. Composition refinement for the emitted final suffix, given its input-byte interface.

```lean
theorem scheduledRows_model (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Oracle) (stored : Bytes) (pf : LiteralByteProtocol.Proof)
    (payload : Nat → LiteralTranscript.Prefix → Slice U8) (k i : Nat) (P : LiteralTranscript.Prefix)
    (lo : 33 ≤ i) (hi : i+k ≤ 40)
    (messages : ∀ j, i ≤ j → j < i+k → ∀ Q : LiteralTranscript.Prefix,
      ∃ m : SelectedTranscriptParams.Message,
        (AspisR33.protocolR33 D E).msg stored pf j Q = .payload m ∧ m.val = framed (payload j Q)) :
    scheduledRows H payload ((AspisR33.protocolR33 D E).msg stored pf) k i P =
      .ok (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored pf k i P)).2
```

`pairs_eq` — `lean/refine/AspisDigOperations.lean:56`. Generic helper: eager paired-read byte program equals the bounded-coordinate chain.

```lean
private theorem pairs_eq (out : List State → List State → C)
    (k : Nat) (s : State) (bs xs : List State) :
    pairs out k s bs xs = rename Addr.toBytes (QuerySampler.chain p out k s bs xs).toProgram
```

`row_eq` — `lean/refine/AspisDigOperations.lean:72`. Schedule normalization: explicit byte-operation row equals the unchanged model row program.

```lean
theorem row_eq (i : Nat) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) :
    row i P m = (LiteralByteSampler.samp i P m).toProgram
```

`run_eq` — `lean/refine/AspisDigOperations.lean:126`. Schedule normalization: causal byte-operation sequence equals rowsR33.

```lean
theorem run_eq (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf : LiteralByteProtocol.Proof) (k i : Nat) (P : LiteralTranscript.Prefix) :
    run (AspisR33.protocolR33 D E) stored pf k i P =
      AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored pf k i P
```

`run40_value` — `lean/refine/AspisDigOperations.lean:140`. Schedule value theorem for rows 0–39.

```lean
theorem run40_value (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf : LiteralByteProtocol.Proof) (H : Oracle)
    (pub : LiteralTranscript.Public) :
    (eval H (run (AspisR33.protocolR33 D E) stored pf 40 0 ⟨pub,[]⟩)).2 =
      AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub pf 40
```

`chain_value` — `lean/refine/AspisDigOperations.lean:149`. Pointwise per-row schedule value equality to chainR33.

```lean
theorem chain_value (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf : LiteralByteProtocol.Proof) (H : Oracle)
    (pub : LiteralTranscript.Public) (i : Nat) :
    let pr := AspisR33.protocolR33 D E
    let P := AspisR33.transcriptR33 pr stored H pub pf i
    (eval H (row i P (pr.msg stored pf i P))).2 =
      (eval H (AspisR33.chainR33 pr stored H pub pf i).toProgram).2
```

`run40_outputs` — `lean/refine/AspisDigOperations.lean:161`. Explicit challenge-list and final-state projection of the schedule value theorem.

```lean
theorem run40_outputs (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf : LiteralByteProtocol.Proof) (H : Oracle)
    (pub : LiteralTranscript.Public) :
    let actual := (eval H (run (AspisR33.protocolR33 D E) stored pf 40 0 ⟨pub,[]⟩)).2
    let model := AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub pf 40
    (actual.rounds.map (fun mc => mc.2.1), UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix actual)) =
      (model.rounds.map (fun mc => mc.2.1), UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix model))
```

`max_fits` — `lean/refine/AspisDigScheduleRun.lean:16`. Arithmetic helper: the existing address cap fits either supported platform width.

```lean
private theorem max_fits : SelectedTranscriptParams.L ≤ Usize.max
```

`parts_flat` — `lean/refine/AspisDigScheduleRun.lean:26`. Representation helper: single-slice requests flatten to their original bytes.

```lean
theorem parts_flat (q : Bytes) (h : q.length ≤ Usize.max) : flatten (parts q h) = q
```

`addr_fits` — `lean/refine/AspisDigScheduleRun.lean:39`. Representation helper: every bounded address is a representable emitted slice.

```lean
private theorem addr_fits (q : Addr SelectedTranscriptParams.L) :
    q.toBytes.length ≤ Usize.max
```

`reify_rename_value` — `lean/refine/AspisDigScheduleRun.lean:46`. Generic interpreter refinement: actual dig H calls realize bounded oracle programs.

```lean
theorem reify_rename_value {α : Type} (H : Oracle)
    (P : Program (Addr SelectedTranscriptParams.L) State α) :
    (reify (rename Addr.toBytes P)).run (dig H) =
      .ok (eval (fun a => H a.toBytes) P).2
```

`rename_bind'` — `lean/refine/AspisDigScheduleRun.lean:66`. Generic structural helper: address renaming commutes with sequencing.

```lean
private theorem rename_bind' {I J A B C : Type} (f : I → J)
    (P : Program I A B) (k : B → Program I A C) :
    rename f (bind P k) = bind (rename f P) (fun b => rename f (k b))
```

`bounded_eq` — `lean/refine/AspisDigScheduleRun.lean:77`. Representation helper: bounded coordinates rename to the explicit byte-operation schedule.

```lean
theorem bounded_eq (pr : AspisR33.ProtocolR33) (stored : Bytes)
    (pf : LiteralByteProtocol.Proof) (k i : Nat) (P : LiteralTranscript.Prefix) :
    rename Addr.toBytes (bounded pr stored pf k i P) = Operations.run pr stored pf k i P
```

`schedule_dig_value` — `lean/refine/AspisDigScheduleRun.lean:92`. Pointwise dig H refinement of the extracted operation schedule to rowsR33, for every row range.

```lean
theorem schedule_dig_value (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf : LiteralByteProtocol.Proof) (k i : Nat)
    (P : LiteralTranscript.Prefix) (H : Oracle) :
    (reify (Operations.run (AspisR33.protocolR33 D E) stored pf k i P)).run (dig H) =
      .ok (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored pf k i P)).2
```

`public_init_behavior` — `lean/refine/AspisDigPublicInit.lean:11`. Local emitted-source helper/refinement: exact opaque public frame or clean length rejection.

```lean
theorem public_init_behavior (H : Oracle) (pub : Slice U8) (root : State) :
    aspis_r1_cost_probe.r1_wire.SemanticTranscript.new (dig H) () pub (bytesOf root) =
      if pub.val.length ≤ U32.max then
        .ok (.Ok (⟨bytesOf (H (AspisR1.RawTranscriptFrameBytes.publicInit
          (pub.val.map byteOf) root)), (), 0#u8⟩ : T))
      else .ok (.Err .Public)
```

### Round-6 validation receipts and handoff

Complete per-attempt commands, source SHA-256, source revision, exit status,
wall time, peak RSS, swap, cgroup limits, admission history, diagnostics and
axioms output are in `P0-DIG-R6-COMPILES.json`. Every compiler invocation was
Lean 4.36.0-rc2, `-j1 -M7000 -DElab.async=false`, through `FV_CAP_G=8 bash
W/fv_slot.sh`, with MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0.
The final passing targets were:

| Attempt | Target | Exit | Wall | Peak RSS (KiB) | Swaps |
|---|---|---:|---:|---:|---:|
| DIG6-final-7 | AspisDigFinalRows.lean | 0 | 0:06.30 | 4381124 | 0 |
| DIG6-suffix-5 | AspisDigSchedule.lean | 0 | 0:04.36 | 4394156 | 0 |
| DIG6-ops-4 | AspisDigOperations.lean | 0 | 0:04.38 | 4399704 | 0 |
| DIG6-run-2 | AspisDigScheduleRun.lean | 0 | 0:03.19 | 4403428 | 0 |
| DIG6-public-4 | AspisDigPublicInit.lean | 0 | 0:04.00 | 4171916 | 0 |
| DIG6-join-2 | AspisDigRound6.lean | 0 | 0:03.27 | 4392216 | 0 |

All eighteen new public theorem audits in the final overlay report exactly
`[propext, Classical.choice, Quot.sound]`. No external axiom appears in these
new audits, so there is no new external trust row to list. The older emitted
sampler refinements retain their already-audited arrayMap/unwrapOrElse
contracts when used in a caller composition; schedule normalization does not
prove those standard-library contracts. RuntimeSha256Value is still required
for a deployed-instance transfer, not for these universally quantified dig H
results.

Failed focused attempts are retained rather than suppressed. DIG6-final-1..5
were namespace, unfolding and elaboration corrections; final-6 passed and
final-7 strengthened the interface to project actual returned state bytes.
The first six final-row source snapshots were reconstructed from the exact
editing commands after the fact; their hashes are explicitly marked with
that provenance in the receipt JSON. The authoritative final source and every
later attempted source were retained/hashed on the host. Failed compiler
elaboration can print sorryAx in an attempted theorem's audit; those attempts
are failures, not accepted evidence. No committed Lean source contains a
sorry, admit, axiom, native_decide or ofReduceBool.

DIG6-suffix-1 was cancelled before any compiler/capped scope launched after
about ten minutes waiting for shared-host load admission; compile-free source
review had changed the pending statement. Only that lane-owned waiting process
was stopped. Its receipt says cancelled, not passed. Suffix-2..4 corrected the
32-byte inverse proof, monadic bind presentation, and byte-index construction;
suffix-5 passed. The causal payload callback correction was made before the
accepted suffix theorem.

DIG6-ops-3 hit elaborator recursion depth at generic `congr` on the query
continuation. The shape was inspected: an opaque bounded address should not
be compared by expanding its padded representation. Ops-4 instead applies
`congrArg` to the already-proved generic paired-read lemma. No recursion limit
or resource cap was raised, and no memory-pressure failure occurred.
Run-1 and public-1..3 were focused arithmetic/qualification/elaboration errors,
not counterexamples. Join-1 exposed the previously known ABS dependency of
the reused round-5 circle closure (`AspisQM31InverseRefine`). Join-2 uses the
same ABS object reference as the accepted round-5 join:
`W/p0/dig/objs:W/p0/abs/objs:$(cat W/p0/lead/lean_path_verifier.txt)`.
No object tree was copied and no ABS source/object was modified. All new leaf
checks before the join used the brief's canonical verifier path.

`P0-DIG-R6-DEPENDENCIES.json` snapshots the final overlay's 66 lane/environment
source and object modules; all 66 sources match this worktree. Read-only
emission, ported-model and Aeneas/Mathlib object sets were reused, as were
unchanged round-5 primitive proofs. The lane footprint is 19 MiB. No package-
wide/frozen-manifest replay, Rust/SBF rebuild, adversarial suite, or unchanged
full regression was run. The final overlay is the focused coherence check;
its only rerun was justified by the missing ABS reference. No source changed
after the final successful checks.

Established: the emitted resume+scalar_k row-33 value bridge, saved-state32
identification and one-row rowsR33 interface; emitted final-suffix composition
on the same causal input bytes; an explicit 0–39 byte-operation schedule with
challenge/final-state equality to chainR33/rowsR33; its Digest32 execution
under dig H for every H; the exact opaque-public initialization/length-reject
behavior; and the row-message supplier inventory above.

The operation schedule is a source-inspected extraction and a proved
normalization, not an equality to the entire emitted verify_hooked term.
The remaining caller deliverable is to compose the emitted primitive equations
with msgsOf (including claims_bytes_protocol_refines and corrected public
bytes), and split the real parser/arithmetic/query/certificate early returns.
In particular a model totalization after query exhaustion must not be
reported as actual source continuation to row 39. No successful-query premise
has been added to hide that obligation, and no source acceptance/security
claim or source query-log transport is asserted here.

Status: target not yet established.

## Lead review of round 6 (zk-11, 16 November 2026)

Accepted.
- Row-33 obligation 3 (resume, then scalar_k, at row 33, equal to rowsR33's step) is proved at value level under dig H.
- The extracted rows 0-39 operation schedule, interpreted with the actual Digest32 calls, equals rowsR33's challenges and final state.
- The message-supplier table is recorded for msgsOf.
The equality is with the extracted schedule, not yet with the whole emitted verify_hooked term. The caller join (Phase 3, item 17) must split every early-failure case listed under "For the eventual caller join". The model's total runner is not evidence that the Rust continues past a failure.
Status: target not yet established.

## Round 7 — msgsOf and byte-supplier/alignment proofs (16 November 2026)

### Scope and exact result

New namespace `AspisRefine.Messages`, in five new modules listed below. The
scope is the pinned packed `verify_hooked`, two-fold path only. No Rust,
emission, Aeneas library, model definition, public byte parser or wallet/key
was changed. `/Users/dominic/ZK/AGENTS.md` was read completely; the environment
check passed all four emission hashes before work began. Compile source
revision is `e87cbb0c484` (the round-6 review), plus the separately hashed new
sources. The read-only verifier emission has the brief's pinned hashes.

`msgsOf D E pub b parsed H` is a mathematical function of stored bytes and H,
with an explicit semantic-parser input and an opaque existing Public carrier.
It neither parses nor constructs pubBytes. `storedView` uses b as the wire,
retaining only `parsed.semantic`; disagreement with `parsed.wire` therefore
cannot change the bytes read from b. Row 0 uses bytes 16..47 as root0. Rows
1..32 use R1's exact rowBytes. Rows 34..39 use the exact stored certificate
slices, framed once. Row 33 uses the R33 byte reader on the actual first-33
prefix under H, including its zero fallback, and hence computes both model
claims rather than taking them from a submitted slot or a free parameter.
`row33_consistent` and `schedule_message` prove agreement with the causal
message function, including row 33, without a message-equality hypothesis.
This H-dependent function is not an executable zero-query prover adapter.

The model message carrier bounds lengths. To give a total constructor on
arbitrary malformed parser views, `bounded` takes at most D bytes;
`bounded_exact` removes this totalization under the explicitly named parser
size fact. Certificate frames always fit without any premise. The root
representation has a zero default on short input and is exactly root0 when
48 <= b.length. These defaults assert no emitted continuation on rejected
inputs. Native slicing success/early returns remain the caller's obligations.

Literal commitment-word annotations at 0, 2 and 30 are zero placeholders;
msg erasure has exactly the proved bytes. No matching-support, literal-word
recovery or commitment-authentication claim follows from this construction.
Such recovery is still required when connecting to the whole soundness game.

### Supplier and alignment closure, with boundaries

* `semantic_supplier`: for every 1 <= r < 27, the full parsed native record
  (including semantic tag and length) equals the corresponding msgsOf bytes.
  Its premise is an individual parser record projection, not a transcript or
  message-equality premise. The actual validated_record indexing/control-flow
  refinement is still part of the emitted caller/parser join.
* `view_suppliers`: all 27 <= r < 33, using individual native View projections.
  Row 28 is proved by native decode -> canonicality -> canonical re-encoding;
  no serialization identity is assumed. Row 30 uses a proved adjacent-slice
  concatenation for folded_root and round1. `native_frame` connects the length
  frame to the actual round-6 emitted-transcript frame. `viewSupplier` is the
  source-inspected byte supplier expression, not a new theorem evaluating
  Prepared.new or second_alpha (including their bounds/wrapping sites).
* `certificate_supplier`: exact original native certificate bytes, framed
  once, at every 34+j. This byte-view equality is total even on short data;
  it is not a claim that the Rust indexing operation succeeds on short data.
* `certificate_decode`: at every j<6 and full packed length, the actual two
  native codec reads before sampling agree with decodePairS of msgsOf(34+j),
  including the Parse-error case. Successful returned values are canonical.
  Full length makes each read slice exactly 64 bytes. The nativeSlice helper
  is a total view, not an alternative semantics for failed source indexing.
* `claims_supplier` and `claims_protocol_supplier`: actual emitted
  claims_bytes serializer equality, respectively with R33's canonical-field
  claimsMessage and P1-CODEC's natural-limb claimsPayload interface. The latter
  has no canonicality premise. Both reuse P1-CODEC theorems, not assumptions.
* `row33_computed` / `row33_serializes`: msgsOf(33) uses the COMPUTED model
  pair. Unconditionally there exist canonical native representatives of that
  pair whose actual emitted claims_bytes result frames to exactly msgsOf(33),
  including read33 failure. This is a representation/serialization result.
  IT DOES NOT identify those representatives with the actual native
  finish_relation_round and fold_sums outputs. Consequently the requested
  equality at row 33 for those actual source outputs remains open. No
  ParseFact or other hypothesis hides that missing arithmetic equality.
* `alignedCert`: the exact existing AlignedCert predicate on the actual
  40-row R33 transcript, with no parser/acceptance/canonicality hypothesis.
* `aligned33`, `take33_transcript40`, `aligned`: the exact existing R1 Aligned
  predicate on take33 of that same transcript, plus AlignedCert, with no
  alignment hypothesis. Public validity and public tag are explicit R-BIND
  obligations because R1's existing Aligned includes a public parse conjunct.
  Nothing here proves that conjunct for the corrected opaque public carrier.

These are byte construction, model transcript alignment, local native codec
and conditional parser-projection joins. They do not constitute equality of
the entire emitted verify_hooked execution, its early returns or its ordered
digest-input list, and do not establish a source acceptance/security theorem.
The round-6 Operations.run normalization and primitive transcript refinements
are reused unchanged. No probability theorem receives an H-dependent prover.

### Exact parser and remaining premises

All parser hypotheses are explicit parameters, not fields of a new structure.
They are named source/target output facts requested in task 4, pending P1-PARSE
round 8. Each is an individual byte projection, size or native decode result;
none assumes msgsOf equality or alignment.

| Name | Exact content / justification |
|---|---|
| ParseFact_rowBounds / ParseFact_bounds | For 0<r<33, length(rowBytes(storedView b parsed,r)) <= D. Removes bounded truncation. Semantic expansion and parser-record bounds must supply it; can be weakened later to only rows below 27, as the later sizes are fixed. |
| ParseFact_wire | parsed.wire=b. Needed only to transfer storedView alignment to the parser's exact Parsed value. parseSummed_header already provides the model implication; native/full parse equivalence remains P1-PARSE's job. |
| ParseFact_length | 48<=b.length for root alignment; b.length=55815 for native opening/certificate supplier theorems. These are separate stated domains, not acceptance assumptions. parsedSummed_length supplies the model result. |
| ParseFact_record / ParseFact_projection | codecModelBytes(record)=parsed.semantic[r]?.getD []. Full expanded framed record returned by the native prefix parser; covers the actual record input, not a claims polynomial. |
| ParseFact_y1 / ParseFact_y | codecModelBytes(v.y1)=expand 29 (slice b 7031 464). |
| ParseFact_inactiveBytes / ParseFact_i | codecModelBytes(inactiveRaw)=slice b 7495 32. |
| ParseFact_decode / ParseFact_read | Actual native WideExact.from_le_bytes(inactiveRaw)=ok(some v.inactive). The local codec theorem derives canonicality and exact reserialization; it is not assumed. |
| ParseFact_round0 / ParseFact_r0 | codecModelBytes(v.round0)=slice b 7527 224. |
| ParseFact_foldedRoot / ParseFact_root | v.folded_root.map(native root bytes)=some(slice b 7751 32). This explicitly selects the two-fold root presence. |
| ParseFact_round1 / ParseFact_r1 | codecModelBytes(v.round1)=slice b 7783 224. |
| ParseFact_final / ParseFact_f | codecModelBytes(v.final_message)=slice b 8007 2048. |
| ParseFact_certificate / ParseFact_cert | codecModelBytes(certificate)=b.drop certificateStart. At packed length this entire tail is exactly 384 bytes, not a detached arbitrary certificate. |
| PublicFact_valid / PublicFact_validity | Exists decoded, SemanticPublicWire.parsePublic(pub.pubBytes)=some decoded. This is the exact public conjunct already in Aligned; R-BIND must discharge it or address the existing carrier contract. It is not evaluated in this construction and is not a parser lane claim. |
| PublicFact_tag / PublicFact_variant | pub.tag=b[8]?.getD 0. Opaque public/variant binding, R-BIND/caller obligation. |
| hc, hr in claims_supplier | CanonE of each arbitrary native serializer input. This local canonical-field serializer theorem is not applied to actual native arithmetic outputs without their canonicality proof. The natural-limb serializer theorem and computed-pair realization have no such premises. |
| Numeric domains | 0<i<27 semantic supplier, 27<=i<33 View supplier, j<6 pair decoder, i<n transcript entry, n<=33 prefix invariance. These are the schedule domains explicitly named in the brief. |

D, E, H, pub, b, parsed, native View/record/inactive bytes/certificate are
ordinary data inputs, not asserted refinements. No PlatformWord64 premise,
external contract, freshness/prior-query premise, assumed alignment, assumed
native/model computed-pair equality or new cryptographic assumption is used.
Only the public-contract and parser-output obligations above are retained.

For eventual caller composition, certificate indexing must be proved to reach
its successful domain (64*j+64<=384 for j<6); short Rust reads abort/reject
rather than following the total nativeSlice view. The prior parser, query,
semantic boundary, final arithmetic and certificate Parse early exits must
all be split, as in the round-6 lead review. A successful all-row model
schedule still says nothing about a Rust continuation after an earlier error.

### Validation and audit

Every compile used a freshly checked absent HOLD file, one lane-owned scope at
a time, FV_CAP_G=8 through W/fv_slot.sh, Lean 4.36.0-rc2 with
`-j1 -M7000 -DElab.async=false`. The smallest changed leaf ran first, followed
by alignment, suppliers, computed-claims representation, then the coherent
Round7 import overlay. W/receipts/DIG7-*/admission.log and limits.txt record
host admission, MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0. No cap or
heartbeats/recursion limit was raised.

Full commands, source-snapshot SHA-256, source revision, status, wall time,
peak RSS, swaps, limits, diagnostics and axioms are retained in
`P0-DIG-R7-COMPILES.json`. All attempted sources are retained in the lane's
quarantine directory. The authoritative passing attempts are listed below.

| Attempt | Target | Exit | Wall | Peak RSS (KiB) | Swaps |
|---|---|---:|---:|---:|---:|
| DIG7-msgs-3 | AspisDigMsgs.lean | 0 | 0:05.35 | 4399340 | 0 |
| DIG7-align-3 | AspisDigMsgsAlignment.lean | 0 | 0:04.45 | 4392884 | 0 |
| DIG7-suppliers-2 | AspisDigMsgsSuppliers.lean | 0 | 0:04.95 | 4407744 | 0 |
| DIG7-claims-3 | AspisDigMsgsClaims.lean | 0 | 0:03.66 | 4398884 | 0 |
| DIG7-join-3 | AspisDigRound7.lean | 0 | 0:03.94 | 4400364 | 0 |

Failed focused attempts remain in the JSON. Msgs-1..2 corrected if-branch
simplification and subtype constructor elaboration. Align-1..2 exposed
concrete transcript projection normalization (200000-heartbeat timeout and a
kernel deep-recursion error), plus use of FS.Prefix.ext as though it were an
equality lemma. Align-3 adds symbolic, generic erased statement/length/take
lemmas before specializing at 33/40; this replaces the problematic reduction
shape instead of increasing limits. Suppliers-1 corrected length/drop/take
arithmetic, a missing explicit ParseFact unfold and the distinction between
RawTranscriptFrameBytes.lengthBytes and PublicInitFrame.lengthBytes.
Claims-1..2 corrected explicit field-carrier elaboration, a namespace and an
explicit claimsPayload unfold for its length lemma. None was a counterexample,
memory kill or unchanged rerun with a larger cap. Failed elaboration may emit
sorryAx in failed audits; those are failures, never accepted evidence.
Join-1 passed; Join-2 adds the previously missing individual le32_public
axioms audit. An automated statement/audit inventory then detected the missing
msgsOf_off33 audit; Join-3 adds it. Both reruns had explicit missing audit
evidence, and no unchanged leaf/dependency was replayed for these audits.

All accepted new public theorem audits contain only subsets of
`[propext, Classical.choice, Quot.sound]`; no emitted external axiom occurs,
so no additional external trust-map row is needed. Round6 axioms evidence is reused unchanged; importing its object does not
re-execute its print commands. RuntimeSha256Value remains the separate trust
boundary for transferring dig H results to the deployed digest instance.
`P0-DIG-R7-DEPENDENCIES.json` snapshots the 83 referenced lane/environment/codec/
ABS source-object modules in the final import closure; every source present
in this worktree matches. The read-only emitted/model/Aeneas/Mathlib objects
and unchanged sampler/codec proofs were reused by reference, never copied.
Codec objects use W/p0/codec/objs; the final overlay additionally references
W/p0/abs/objs for Round6's inherited inverse dependency, as in round 6.
No frozen-manifest/package-wide replay, Rust/SBF build, runtime/adversarial
suite or unchanged full regression ran. Lane footprint is approximately
20 MiB, under the 3 GiB limit.

### Full new theorem statements and classification

The following statements are copied from the final checked sources; file:line
references are relative to docs/research/future-version. The preceding scope
and premise inventory applies to all of them. Helper statements are included
so no conclusion is promoted by its name.

`bounded_exact` — `lean/refine/AspisDigMsgs.lean:23`. Byte-construction/representation helper; row33_consistent is model causal-slot consistency, not native arithmetic.

```lean
theorem bounded_exact (bs : Bytes) (h : bs.length ≤ SelectedTranscriptParams.D) :
    (bounded bs).val = bs
```

`rootState_bytes` — `lean/refine/AspisDigMsgs.lean:30`. Byte-construction/representation helper; row33_consistent is model causal-slot consistency, not native arithmetic.

```lean
theorem rootState_bytes (b : Bytes) (h : 48 ≤ b.length) :
    bytes (rootState b) = slice b 16 32
```

`msgsOf_off33` — `lean/refine/AspisDigMsgs.lean:63`. Byte-construction/representation helper; row33_consistent is model causal-slot consistency, not native arithmetic.

```lean
theorem msgsOf_off33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed)
    (H : Bytes → State) (i : Nat) (hi : i ≠ 33) :
    msgsOf D E pub b parsed H i = baseMsgs b parsed i
```

`early_bytes` — `lean/refine/AspisDigMsgs.lean:74`. Byte-construction/representation helper; row33_consistent is model causal-slot consistency, not native arithmetic.

```lean
theorem early_bytes (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed)
    (H : Bytes → State) (ParseFact_bounds : ParseFact_rowBounds b parsed)
    (i : Nat) (lo : 0 < i) (hi : i < 33) :
    LiteralTranscript.erase (msgsOf D E pub b parsed H i) =
      .payload ⟨rowBytes (storedView b parsed) i, ParseFact_bounds i lo hi⟩
```

`framed_length` — `lean/refine/AspisDigMsgs.lean:89`. Byte-construction/representation helper; row33_consistent is model causal-slot consistency, not native arithmetic.

```lean
theorem framed_length (bs : Bytes) : (framed bs).length = 4 + bs.length
```

`cert_bound` — `lean/refine/AspisDigMsgs.lean:92`. Byte-construction/representation helper; row33_consistent is model causal-slot consistency, not native arithmetic.

```lean
theorem cert_bound (b : Bytes) (j : Nat) :
    (framed (certificatePayload b j)).length ≤ SelectedTranscriptParams.D
```

`certificate_bytes` — `lean/refine/AspisDigMsgs.lean:99`. Byte-construction/representation helper; row33_consistent is model causal-slot consistency, not native arithmetic.

```lean
theorem certificate_bytes (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed)
    (H : Bytes → State) (j : Nat) :
    LiteralTranscript.erase (msgsOf D E pub b parsed H (34+j)) =
      .payload ⟨framed (certificatePayload b j), cert_bound b j⟩
```

`prefix_msgsOf` — `lean/refine/AspisDigMsgs.lean:111`. Byte-construction/representation helper; row33_consistent is model causal-slot consistency, not native arithmetic.

```lean
theorem prefix_msgsOf (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed)
    (H : Bytes → State) (n : Nat) (hn : n ≤ 33) :
    AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub
      (msgsOf D E pub b parsed H) n =
    AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub (baseMsgs b parsed) n
```

`row33_consistent` — `lean/refine/AspisDigMsgs.lean:125`. Byte-construction/representation helper; row33_consistent is model causal-slot consistency, not native arithmetic.

```lean
theorem row33_consistent (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State) :
    msgsOf D E pub b parsed H 33 = AspisR33.derived33 b
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub
        (msgsOf D E pub b parsed H) 33)
```

`transcript_entry` — `lean/refine/AspisDigMsgsAlignment.lean:15`. Model construction/alignment theorem for the actual causal transcript; no emitted caller control-flow claim.

```lean
theorem transcript_entry (pr : AspisR33.ProtocolR33) (b : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (n i : Nat) (hi : i < n) :
    ∃ c, (AspisR33.transcriptR33 pr b H pub pf n).rounds[i]? =
      some (pr.msg b pf i (AspisR33.transcriptR33 pr b H pub pf i), c)
```

`transcript_statement` — `lean/refine/AspisDigMsgsAlignment.lean:43`. Model construction/alignment theorem for the actual causal transcript; no emitted caller control-flow claim.

```lean
theorem transcript_statement (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State) (n : Nat) :
    (transcript D E pub b parsed H n).statement = pub
```

`transcript_length` — `lean/refine/AspisDigMsgsAlignment.lean:48`. Model construction/alignment theorem for the actual causal transcript; no emitted caller control-flow claim.

```lean
theorem transcript_length (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State) (n : Nat) :
    (transcript D E pub b parsed H n).rounds.length = n
```

`transcript_take` — `lean/refine/AspisDigMsgsAlignment.lean:54`. Model construction/alignment theorem for the actual causal transcript; no emitted caller control-flow claim.

```lean
theorem transcript_take (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State) (i k : Nat) :
    (⟨(transcript D E pub b parsed H (i+k)).statement,
      (transcript D E pub b parsed H (i+k)).rounds.take i⟩ : RawCutTranscriptRun.ErasedPrefix) =
      transcript D E pub b parsed H i
```

`erased_entry` — `lean/refine/AspisDigMsgsAlignment.lean:66`. Model construction/alignment theorem for the actual causal transcript; no emitted caller control-flow claim.

```lean
theorem erased_entry (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (n i : Nat) (hi : i < n) :
    ∃ c, (transcript D E pub b parsed H n).rounds[i]? =
      some (LiteralTranscript.erase (msgsOf D E pub b parsed H i), c)
```

`alignedCert` — `lean/refine/AspisDigMsgsAlignment.lean:87`. Model construction/alignment theorem for the actual causal transcript; no emitted caller control-flow claim.

```lean
theorem alignedCert (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State) :
    AspisOneTx.AlignedCert (storedView b parsed) (transcript D E pub b parsed H 40)
```

`aligned33` — `lean/refine/AspisDigMsgsAlignment.lean:105`. Model construction/alignment theorem for the actual causal transcript; no emitted caller control-flow claim.

```lean
theorem aligned33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (ParseFact_length : 48 ≤ b.length)
    (ParseFact_bounds : ParseFact_rowBounds b parsed)
    (PublicFact_validity : PublicFact_valid pub) (PublicFact_variant : PublicFact_tag pub b) :
    Aligned (storedView b parsed) (transcript D E pub b parsed H 33)
```

`take33_transcript40` — `lean/refine/AspisDigMsgsAlignment.lean:129`. Model construction/alignment theorem for the actual causal transcript; no emitted caller control-flow claim.

```lean
theorem take33_transcript40 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State) :
    AspisOneTx.take33 (transcript D E pub b parsed H 40) =
      transcript D E pub b parsed H 33
```

`aligned` — `lean/refine/AspisDigMsgsAlignment.lean:136`. Model construction/alignment theorem for the actual causal transcript; no emitted caller control-flow claim.

```lean
theorem aligned (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (ParseFact_wire : parsed.wire = b)
    (ParseFact_length : 48 ≤ b.length)
    (ParseFact_bounds : ParseFact_rowBounds b parsed)
    (PublicFact_validity : PublicFact_valid pub) (PublicFact_variant : PublicFact_tag pub b) :
    Aligned parsed (AspisOneTx.take33 (transcript D E pub b parsed H 40)) ∧
      AspisOneTx.AlignedCert parsed (transcript D E pub b parsed H 40)
```

`le32_eq` — `lean/refine/AspisDigMsgsSuppliers.lean:17`. Local native-codec or parser-projection-conditioned supplier byte theorem; no whole emitted caller refinement.

```lean
theorem le32_eq (n : Nat) : le32 n = RawTranscriptFrameBytes.lengthBytes n
```

`le32_public` — `lean/refine/AspisDigMsgsSuppliers.lean:21`. Local native-codec or parser-projection-conditioned supplier byte theorem; no whole emitted caller refinement.

```lean
theorem le32_public (n : Nat) : le32 n = PublicInitFrame.lengthBytes n
```

`native_frame` — `lean/refine/AspisDigMsgsSuppliers.lean:24`. Local native-codec or parser-projection-conditioned supplier byte theorem; no whole emitted caller refinement.

```lean
theorem native_frame (s : Slice U8) :
    FinalRows.framed s = framed (codecModelBytes s)
```

`nativeSlice_bytes` — `lean/refine/AspisDigMsgsSuppliers.lean:37`. Local native-codec or parser-projection-conditioned supplier byte theorem; no whole emitted caller refinement.

```lean
theorem nativeSlice_bytes (s : Slice U8) (off len : Nat) :
    codecModelBytes (nativeSlice s off len) = slice (codecModelBytes s) off len
```

`semantic_supplier` — `lean/refine/AspisDigMsgsSuppliers.lean:46`. Local native-codec or parser-projection-conditioned supplier byte theorem; no whole emitted caller refinement.

```lean
theorem semantic_supplier (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (ParseFact_bounds : ParseFact_rowBounds b parsed)
    (i : Nat) (lo : 0 < i) (hi : i < 27) (record : Slice U8)
    (ParseFact_projection : ParseFact_record parsed i record) :
    ∃ m, LiteralTranscript.erase (msgsOf D E pub b parsed H i) = .payload m ∧
      codecModelBytes record = m.val
```

`inactive_reserializes` — `lean/refine/AspisDigMsgsSuppliers.lean:58`. Local native-codec or parser-projection-conditioned supplier byte theorem; no whole emitted caller refinement.

```lean
theorem inactive_reserializes (raw : Slice U8) (x : aspis_core.field.wide_exact.WideExact)
    (ParseFact_decode : aspis_core.field.wide_exact.WideExact.from_le_bytes raw = .ok (some x)) :
    CanonE x ∧ codecModelBytes (Array.to_slice (codecEncoderBytes x)) = codecModelBytes raw
```

`adjacent_slices` — `lean/refine/AspisDigMsgsSuppliers.lean:96`. Local native-codec or parser-projection-conditioned supplier byte theorem; no whole emitted caller refinement.

```lean
private theorem adjacent_slices (b : Bytes) (off n m : Nat) (h : off+n ≤ b.length) :
    slice b off n ++ slice b (off+n) m = slice b off (n+m)
```

`view_suppliers` — `lean/refine/AspisDigMsgsSuppliers.lean:106`. Local native-codec or parser-projection-conditioned supplier byte theorem; no whole emitted caller refinement.

```lean
theorem view_suppliers (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (v : verifier.View) (inactiveRaw : Slice U8)
    (ParseFact_bounds : ParseFact_rowBounds b parsed) (ParseFact_length : b.length = 55815)
    (ParseFact_y : ParseFact_y1 b v)
    (ParseFact_i : ParseFact_inactiveBytes b inactiveRaw)
    (ParseFact_read : aspis_core.field.wide_exact.WideExact.from_le_bytes inactiveRaw = .ok (some v.inactive))
    (ParseFact_r0 : ParseFact_round0 b v) (ParseFact_root : ParseFact_foldedRoot b v)
    (ParseFact_r1 : ParseFact_round1 b v) (ParseFact_f : ParseFact_final b v)
    (i : Nat) (lo : 27 ≤ i) (hi : i < 33) :
    ∃ m, LiteralTranscript.erase (msgsOf D E pub b parsed H i) = .payload m ∧
      viewSupplier v i = m.val
```

`certificate_supplier` — `lean/refine/AspisDigMsgsSuppliers.lean:132`. Local native-codec or parser-projection-conditioned supplier byte theorem; no whole emitted caller refinement.

```lean
theorem certificate_supplier (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (certificate : Slice U8) (ParseFact_cert : ParseFact_certificate b certificate)
    (j : Nat) :
    ∃ m, LiteralTranscript.erase (msgsOf D E pub b parsed H (34+j)) = .payload m ∧
      FinalRows.framed (nativeSlice certificate (64*j) 64) = m.val
```

`certificate_decode` — `lean/refine/AspisDigMsgsSuppliers.lean:144`. Local native-codec or parser-projection-conditioned supplier byte theorem; no whole emitted caller refinement.

```lean
theorem certificate_decode (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (certificate : Slice U8) (ParseFact_cert : ParseFact_certificate b certificate)
    (ParseFact_length : b.length = 55815) (j : Nat) (hj : j < 6) :
    ∃ result : Option (aspis_core.field.wide_exact.WideExact × aspis_core.field.wide_exact.WideExact),
      codecReadPair (nativeSlice certificate (64*j) 64) = .ok (match result with
        | none => .Err verifier.Error.Parse | some p => .Ok p) ∧
      result.map (fun p => (absE p.1, absE p.2)) =
        AspisOneTx.decodePairS (msgsOf D E pub b parsed H (34+j)) ∧
      (∀ p, result = some p → CanonE p.1 ∧ CanonE p.2)
```

`claims_supplier` — `lean/refine/AspisDigMsgsSuppliers.lean:179`. Local native-codec or parser-projection-conditioned supplier byte theorem; no whole emitted caller refinement.

```lean
theorem claims_supplier (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (hc : CanonE claim) (hr : CanonE rhs2) :
    ∃ raw : Array U8 64#usize,
      verifier.candidate.one_tx.claims_bytes claim rhs2 = .ok raw ∧
      LiteralTranscript.erase (AspisR33.claimsMessage (absE claim) (absE rhs2)) =
        .payload (AspisRows40.Protocol.finalMessage (codecModelBytes (Array.to_slice raw))
          (by have hh
```

`absCM31_surjective` — `lean/refine/AspisDigMsgsClaims.lean:14`. Representation/serializer realization of model-computed values; no identification with actual native arithmetic outputs.

```lean
private theorem absCM31_surjective (z : AspisV8R15.ExactTowerBase.CM31Exact) :
    ∃ x : aspis_core.field.CM31, CanonCM31 x ∧ absCM31 x = z
```

`absQM31_surjective` — `lean/refine/AspisDigMsgsClaims.lean:23`. Representation/serializer realization of model-computed values; no identification with actual native arithmetic outputs.

```lean
private theorem absQM31_surjective (z : AspisV8R15.ExactTowerBase.QM31Exact) :
    ∃ x : aspis_core.field.QM31, CanonQM31 x ∧ absQM31 x = z
```

`absE_surjective` — `lean/refine/AspisDigMsgsClaims.lean:32`. Representation/serializer realization of model-computed values; no identification with actual native arithmetic outputs.

```lean
theorem absE_surjective (z : AspisWideTower.WideExact) :
    ∃ x : aspis_core.field.wide_exact.WideExact, CanonE x ∧ absE x = z
```

`row33_computed` — `lean/refine/AspisDigMsgsClaims.lean:50`. Representation/serializer realization of model-computed values; no identification with actual native arithmetic outputs.

```lean
theorem row33_computed (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : OraclePortCompactDraft.Parsed)
    (H : Bytes → State) :
    msgsOf D E pub b parsed H 33 =
      AspisR33.claimsMessage (computedPair D E pub b parsed H).1
        (computedPair D E pub b parsed H).2
```

`row33_serializes` — `lean/refine/AspisDigMsgsClaims.lean:66`. Representation/serializer realization of model-computed values; no identification with actual native arithmetic outputs.

```lean
theorem row33_serializes (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : OraclePortCompactDraft.Parsed)
    (H : Bytes → State) :
    ∃ (claim rhs2 : aspis_core.field.wide_exact.WideExact) (raw : Array U8 64#usize),
      CanonE claim ∧ CanonE rhs2 ∧
      absE claim = (computedPair D E pub b parsed H).1 ∧
      absE rhs2 = (computedPair D E pub b parsed H).2 ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes claim rhs2 = .ok raw ∧
      LiteralTranscript.erase (msgsOf D E pub b parsed H 33) =
        .payload (AspisRows40.Protocol.finalMessage (codecModelBytes (Array.to_slice raw))
          (by have hh
```

`claims_protocol_supplier` — `lean/refine/AspisDigMsgsClaims.lean:91`. Representation/serializer realization of model-computed values; no identification with actual native arithmetic outputs.

```lean
theorem claims_protocol_supplier (claim rhs2 : aspis_core.field.wide_exact.WideExact) :
    ∃ raw : Array U8 64#usize,
      aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes claim rhs2 = .ok raw ∧
      FinalRows.framed (Array.to_slice raw) =
        (AspisRows40.Protocol.finalMessage
          (AspisRows40.Protocol.claimsPayload (codecWideLimbs claim) (codecWideLimbs rhs2))
          (AspisRows40.Protocol.pair_length _ _ rfl rfl)).val
```

`schedule_message` — `lean/refine/AspisDigRound7.lean:15`. Model causal schedule-message identity; no emitted caller execution or source query-log transport.

```lean
theorem schedule_message (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : OraclePortCompactDraft.Parsed)
    (H : Bytes → State) (i : Nat) :
    (AspisR33.protocolR33 D E).msg b (msgsOf D E pub b parsed H) i
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub
        (msgsOf D E pub b parsed H) i) = msgsOf D E pub b parsed H i
```

### Round-7 handoff

Established: total pointwise msgsOf with opaque public input; row 1..32
supplier equations under named parser projections; exact row 34..39
certificate bytes and whole optional pair-read correspondence; emitted
claims serializers and unconditional realization of the model-computed
row-33 pair; causal slot consistency; and construction proofs of AlignedCert
and R1 Aligned under the explicit public/parser facts above.

Remaining blocker: actual native claim/rhs2 arithmetic outputs have not been
identified with read33's computed model pair. Row33 serialization realization
must not be reported as that source-output equality. Parser projection facts
await P1-PARSE round 8; public validity/tag await R-BIND. Literal-word recovery,
early-return caller composition and whole-source ordered digest-input
transport remain open. Next deliverable: combine those parser/public facts
and native arithmetic refinement with these byte theorems at the actual
verify_hooked call sites, splitting all rejected cases. Round-7 work does not
close the full requested row-33 actual-supplier equality or the release target.

Status: target not yet established.


## Round 8 — row-33 returned values and landed parser composition

Merged `origin/future-version` (5598d80510a0bd0834456dd45fb29f5d22f2d3c4)
in one merge operation, producing 6b8a328603ed1c9e418d33e944b63b3a08883db6.
The incoming relation, parser, and public-byte equation sources are retained.
Public bytes stay opaque in this lane; public premises remain assigned to R-BIND.
No Rust, emitted Lean, Aeneas library, model definition, or key was changed.

### Established claims and scope

`claim_after_two_rounds` identifies the actual values returned by successful
emitted `finish_relation_round` calls. The final native claim is canonical and
its abstraction is the second polynomial evaluated at the second challenge.
It invokes P1-ACC's `finish_relation_round_refines` twice, retaining its
rejection behaviour upstream. This is a successful-call source-helper
refinement, not a proof that the complete verifier reaches those calls.
P1-ACC's `two_relation_rounds_boundaries` supplies both boundary identities;
that unchanged theorem is audited in the final overlay.

`row33_relation_fold` composes those actual returned values, the geometry
interface below, the actual `claims_bytes` serializer, and the existing R33
reader. It establishes all four conclusions in its full statement: claim
value, rhs2 value, the exact `msgsOf ... 33` message identity, and successful
native serialization whose erased message is the same row. It uses
`read33Bytes_typed_agreement` after deriving parser success and prefix
alignment. It is conditional source/model composition at these cuts, not a
whole `verify_hooked` execution or ordered-query refinement.

`GeomFact_rhs2` is the explicitly authorized pending P1-GEOM target, not an
axiom and not a discharged theorem. Its exact downstream shape is printed
below: for the displayed fixed fold inputs and fixed corresponding model
`d`, `q`, and `modelRho`, every successful `fold_sums` result has canonical
`rhs2` and its abstraction equals `rhs2Of eK modelRho (values d q)`.
Canonicality is included because the native serializer's model equality
requires canonical limbs. The definition contains no universal assertion
that arbitrary model data correspond to arbitrary fold inputs: the caller
must instantiate and discharge this proposition for its corresponding inputs.
The lead must replace this hypothesis with P1-GEOM's proved instance at merge,
including the native/model input correspondences and domain conditions.

### Premises before and after

The Round-7 theorems are retained for compatibility. New adapters use the
landed results without changing carriers or conclusions:

- `packed_parsed`: replaces an assumed `parseSummed ... = some parsed` by
  actual `packedBufferedParsePath` at the exact scratch-buffer cut and the
  named external `sliceArrayNe` contract. No M31/QM31/Wide codec premise remains.
- `packed_wire_length`: derives wire identity and length 55815 from that
  path; these are no longer hypotheses of the row-33 composition.
- `packed_record`: derives `ParseFact_record` from an actual record-list
  lookup in the returned `Prefix`. `packed_semantic_supplier` composes it
  with the old semantic supplier, removing the assumed byte projection.
- `packed_certificate_projection`: derives `ParseFact_certificate` for the
  native slice of the whole packed proof tail. It is unconditional and
  requires no successful decode.

Retained caller obligations are explicit, not hidden in a new structure:

- `hsource`: the actual successful buffered parser-stage path, before the
  public/cryptographic continuation. Parser allocation and full caller
  control flow are outside this cut, as in P1-PARSE's theorem.
- `hbounds` / `ParseFact_rowBounds`: the expanded row carrier-size bound.
  The landed parser equivalence does not state this bound. The adapter does
  not assume any message equality. This remains a row-size proof obligation.
- `hrecord`: an actual indexed record lookup, rather than a byte equality.
  The caller must select the record it actually supplies.
- The old opening-stage view projection premises (`ParseFact_y1`, inactive
  bytes/read, round0, foldedRoot, round1, final) remain in `view_suppliers`.
  P1-PARSE's buffered equivalence abstracts `Prefix.records` and wire bytes;
  it does not export these particular `View` field equations. Its internal
  wide-view and expansion proofs can support their next concrete adapter.
- `hb0`, `hb1`: seven canonical decoded coefficient projections for the
  actual native round-byte slices, exactly P1-ACC's `Coefficients` domain.
- `ha0`, `ha1`, `hc`: canonical sampler challenges and initial claim,
  exactly the input domain of P1-ACC's relation refinement. Successful
  call equations `h0`, `h1` describe the reached native calls; canonicality
  of the final claim is proved, not assumed.
- `hq`, `hi`: query and typed-input reader successes on the same first-33
  model prefix. These are outstanding sampler/semantic caller joins, not
  parser-equivalence assumptions or acceptance assumptions.
- `hpoly`, `halpha`: second-polynomial and challenge projections of that
  typed input. These identify data fields, not either computed claim or
  rhs2. They remain joins between the native round coefficients/challenge
  and the model typed reader.
- `hsums`: actual success of the displayed emitted `fold_sums` call.
  `GeomFact_rhs2` alone provides its pending arithmetic refinement.
- `hpublic`, `htag`: unchanged `PublicFact_valid` and `PublicFact_tag`;
  public bytes remain opaque. Their discharge belongs to R-BIND.
- `Contract_sliceArrayNe`: the landed parser's named external contract,
  `AspisContracts.CoreArraySliceOps.sliceArrayNe`.

All other parameters in the displayed statements are ordinary data, byte
slices, instances, indices, or the pointwise oracle function H. Bounded indices
in `packed_semantic_supplier` are its row-domain conditions. No hypothesis
asserts the claim evaluation or message equality that these theorems prove.

### Validation and trust audit

The environment check `bash W/p0/env/check_env.sh` ran once at start and
verified all four pinned emission source hashes. Before every compile the
launch command tested `W/p0/HOLD`; no hold was present at those launches.
All compiles used `FV_CAP_G=8 bash W/fv_slot.sh`, one lane scope at a time,
`lean -j1 -M7000 -DElab.async=false`, MemoryHigh 6 GiB, MemoryMax 8 GiB,
MemorySwapMax 0. Objects were reused by reference on LEAN_PATH, with the dig
overlay first and codec/parse/acc/abs/sem caches before the recorded verifier
environment. The missing contracts in the overlay were supplied by symlinks
to the existing parse/abs objects, without copying an object tree.

`P0-DIG-R8-COMPILES.json` records every attempt, exact command, source revision
and SHA-256, exit, wall, peak RSS, swap, cgroup limits/events and full audit
output. Failed-source hashes are reconstructed from the exact recorded source
edits; final-source hashes are directly computed. `P0-DIG-R8-DEPENDENCIES.json`
records the resolved reused source/object hashes. The seven older parser
cache source copies differ from their merged repository files only by trailing
whitespace; both exact and trailing-whitespace-normalized hashes are recorded.
No semantic source discrepancy was found. This does not require a rebuild. Final successful focused
checks were parser-7, relation-6, then the coherent `AspisDigRound8` overlay
join-1 exactly once. No package-wide replay or unrelated runtime suite ran.

Final focused/overlay receipts (peak RSS as reported by `/usr/bin/time -v`):

| Attempt | Target | Exit | Wall | Peak RSS (KiB) | Swaps |
|---|---|---:|---|---:|---:|
| DIG8-parser-7 | AspisDigMsgsParser | 0 | 0:06.08 | 4386608 | 0 |
| DIG8-relation-6 | AspisDigMsgsRelation | 0 | 0:08.38 | 4428704 | 0 |
| DIG8-join-1 | AspisDigRound8 | 0 | 0:03.93 | 4415136 | 0 |

Failed attempts are preserved: parser-1 lacked the codec cache; parser-2
encountered first-directory module resolution for contracts; parser-3 through
parser-5 exposed a byte-view normalization issue and one identifier typo.
Parser-6 passed before the certificate/semantic adapters were added, which
justified parser-7. Relation-1/2 hit instance-unification during a duplicate
boundary restatement; the unchanged upstream boundary theorem is reused
instead. Relation-3 exposed an obsolete tuple pattern after that edit.
Relation-4/5 exposed expensive unfolding while proving `take33` is identity
on a length-33 transcript. The replacement proves that generic structural
fact first on symbolic prefix fields, then applies it. No memory-killed job,
cap increase, concrete recurrence reduction, or unchanged full replay occurred.

Final audits contain only propext, Classical.choice, Quot.sound and these
pinned emission externals (trust map at research 3dbb6b35d88,
`ASPIS-VERIFIER-TRUST-MAP-d634ff96a62.tsv`):

- `Slice.Insts.CoreCmpPartialEqArray.eq` and `.ne`: CoreArraySliceOps (HM-D),
  slice/array equality rows. Their behavioural use is through the landed
  explicit contract; no new external contract is introduced here.
- `alloc.collections.TryReserveError` (opaque type) and
  `alloc.vec.Vec.try_reserve_exact`: AllocatorABICompilerSourceToELF +
  TrustedStd, the allocator type and reserve-exact rows. These appear in the
  statement's emitted fold operation. This lane adds no allocator behaviour
  contract and does not prove allocation success.

The actual claim theorem has only the three logical axioms. Failed compile
outputs containing `sorryAx` are diagnostics, never accepted artifacts; the
final focused and overlay audits contain none. The proof of the private
`take33_self` helper is a generic model-prefix list fact, not source refinement.

### Full statements and locations

`packed_parsed` — `lean/refine/AspisDigMsgsParser.lean:12`.

```lean
theorem packed_parsed
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (hsource : Parser.packedBufferedParsePath proof source) :
    AspisOneTx.parseSummed (codecModelBytes proof) =
      some (Parser.abstractPackedParsed proof source)
```

`packed_wire_length` — `lean/refine/AspisDigMsgsParser.lean:22`.

```lean
theorem packed_wire_length
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (hsource : Parser.packedBufferedParsePath proof source) :
    (Parser.abstractPackedParsed proof source).wire = codecModelBytes proof ∧
      (codecModelBytes proof).length = 55815
```

`packed_record` — `lean/refine/AspisDigMsgsParser.lean:33`.

```lean
theorem packed_record (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (i : Nat) (record : Slice U8) (hrecord : source.2.records.val[i]? = some record) :
    ParseFact_record (Parser.abstractPackedParsed proof source) i record
```

`packed_certificate_projection` — `lean/refine/AspisDigMsgsParser.lean:41`.

```lean
theorem packed_certificate_projection (proof : Slice U8) :
    ParseFact_certificate (codecModelBytes proof)
      (nativeSlice proof AspisOneTx.certificateStart proof.val.length)
```

`packed_semantic_supplier` — `lean/refine/AspisDigMsgsParser.lean:54`.

```lean
theorem packed_semantic_supplier
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (proof : Slice U8)
    (source : verifier.View × r1_wire.Prefix) (H : Bytes → State)
    (hbounds : ParseFact_rowBounds (codecModelBytes proof) (Parser.abstractPackedParsed proof source))
    (i : Nat) (lo : 0 < i) (hi : i < 27) (record : Slice U8)
    (hrecord : source.2.records.val[i]? = some record) :
    ∃ m, LiteralTranscript.erase (msgsOf D E pub (codecModelBytes proof)
      (Parser.abstractPackedParsed proof source) H i) = .payload m ∧
      codecModelBytes record = m.val
```

`claim_after_two_rounds` — `lean/refine/AspisDigMsgsRelation.lean:13`.

```lean
theorem claim_after_two_rounds (b0 b1 : Slice U8)
    (c0 c1 : Fin 7 → AspisWideTower.WideExact)
    (hb0 : Relation.Coefficients b0 c0) (hb1 : Relation.Coefficients b1 c1)
    (alpha0 alpha1 initial claim0 claim1 : aspis_core.field.wide_exact.WideExact)
    (ha0 : CanonE alpha0) (ha1 : CanonE alpha1) (hc : CanonE initial)
    (h0 : verifier.finish_relation_round b0 alpha0 initial 0#usize = .ok (.Ok claim0))
    (h1 : verifier.finish_relation_round b1 alpha1 claim0 1#usize = .ok (.Ok claim1)) :
    CanonE claim1 ∧
      absE claim1 = @Polynomial.eval AspisWideTower.WideExact Relation.wideDirectSemiring
        (absE alpha1) (OpeningPolynomialView.polynomial c1)
```

`GeomFact_rhs2` — `lean/refine/AspisDigMsgsRelation.lean:40`.

```lean
def GeomFact_rhs2 (openings : Slice U8) (queries : Array U32 22#usize)
    (rho : aspis_core.field.QM31)
    (alpha : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (geometry : verifier.QueryGeometry) (hook : verifier.candidate.one_tx.Hook)
    (d : Relation.ModelData) (q : Fin 22 → Fin 262144)
    (modelRho : AspisAcceptance.KQ) : Prop :=
  ∀ sums, verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry hook =
      .ok (.Ok sums) → CanonE sums.rhs2 ∧
    absE sums.rhs2 = AspisFuture.StageD.rhs2Of LiteralOpeningView.eK modelRho
      (QueryResidualBridge.values d q)

```

`take33_self` — `lean/refine/AspisDigMsgsRelation.lean:61`.

```lean
private theorem take33_self (tr : RawCutTranscriptRun.ErasedPrefix)
    (h : tr.rounds.length ≤ 33) : AspisOneTx.take33 tr = tr
```

`row33_relation_fold` — `lean/refine/AspisDigMsgsRelation.lean:71`.

```lean
theorem row33_relation_fold
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (proof : Slice U8)
    (source : verifier.View × r1_wire.Prefix)
    (hsource : Parser.packedBufferedParsePath proof source)
    (H : Bytes → State)
    (hbounds : ParseFact_rowBounds (codecModelBytes proof) (Parser.abstractPackedParsed proof source))
    (hpublic : PublicFact_valid pub) (htag : PublicFact_tag pub (codecModelBytes proof))
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (hq : OraclePortSelectedDraft.queries
      (AspisOneTx.take33 (transcript D E pub (codecModelBytes proof)
        (Parser.abstractPackedParsed proof source) H 33)) = some q)
    (hi : OraclePortStoredDecisionDraftC4.input (Parser.abstractPackedParsed proof source) q
      (AspisOneTx.take33 (transcript D E pub (codecModelBytes proof)
        (Parser.abstractPackedParsed proof source) H 33)) = some i)
    (c0 c1 : Fin 7 → AspisWideTower.WideExact)
    (hb0 : Relation.Coefficients source.1.round0 c0)
    (hb1 : Relation.Coefficients source.1.round1 c1)
    (alpha0 alpha1 initial claim0 claim1 : aspis_core.field.wide_exact.WideExact)
    (ha0 : CanonE alpha0) (ha1 : CanonE alpha1) (hc : CanonE initial)
    (h0 : verifier.finish_relation_round source.1.round0 alpha0 initial 0#usize = .ok (.Ok claim0))
    (h1 : verifier.finish_relation_round source.1.round1 alpha1 claim0 1#usize = .ok (.Ok claim1))
    (hpoly : i.data.p1 = OpeningPolynomialView.polynomial c1)
    (halpha : i.data.alpha1 = absE alpha1)
    (openings : Slice U8) (queries : Array U32 22#usize) (rho : aspis_core.field.QM31)
    (alpha : Array aspis_core.field.wide_exact.WideExact 2#usize)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (geometry : verifier.QueryGeometry) (hook : verifier.candidate.one_tx.Hook)
    (sums : verifier.candidate.one_tx.FoldSums)
    (hsums : verifier.candidate.one_tx.fold_sums openings queries rho alpha g geometry hook = .ok (.Ok sums))
    (GeomFact_rhs2 : GeomFact_rhs2 openings queries rho alpha g geometry hook i.data q
      (SelectedChallengeMap.rhoOf i.rho)) :
    absE claim1 = i.data.p1.eval i.data.alpha1 ∧
    absE sums.rhs2 = AspisFuture.StageD.rhs2Of LiteralOpeningView.eK
      (SelectedChallengeMap.rhoOf i.rho) (QueryResidualBridge.values i.data q) ∧
    msgsOf D E pub (codecModelBytes proof) (Parser.abstractPackedParsed proof source) H 33 =
      AspisR33.claimsMessage (absE claim1) (absE sums.rhs2) ∧
    ∃ raw : Array U8 64#usize,
      verifier.candidate.one_tx.claims_bytes claim1 sums.rhs2 = .ok raw ∧
      LiteralTranscript.erase (msgsOf D E pub (codecModelBytes proof)
        (Parser.abstractPackedParsed proof source) H 33) =
        .payload (AspisRows40.Protocol.finalMessage (codecModelBytes (Array.to_slice raw))
          (by have hh := raw.property; simp [codecModelBytes,Array.to_slice]))
```

### Round-8 handoff

Established: actual two-call returned claim canonicality/evaluation; packed
parser success, wire/length, semantic record and whole-tail certificate
projection adapters; conditional actual-native claim/rhs2 serialization and
row-33 derived-message equality. Assumptions and remaining caller joins are
listed above; the sole authorized pending arithmetic interface is
`GeomFact_rhs2`. Public bytes remain opaque.

Validated: focused parser and relation modules, then one coherent overlay
and axioms audit; existing dependencies reused by reference. All successful
final targets exit 0, use under 8 GiB, and report zero swaps.

Remaining blocker: discharge geometry's rhs2 interface and the listed native
sampler/typed-input/polynomial/row-size/View projections, then compose reached
control flow and whole-source ordered digest-input transport. Next deliverable:
replace `GeomFact_rhs2` with P1-GEOM's theorem and connect the remaining caller
projections. Status: target not yet established.

## Lead review of rounds 7-8 (zk-11, 16 November 2026)

Accepted.
- msgsOf, with supplier equations for rows 1-32 and 34-39, the row-33 serialization and consistency, and alignment.
- Row-33 obligation 2 (claim half) from P1-ACC's relation rounds, composed with the row-33 serialization. It is conditional on GeomFact_rhs2, which lane P1-GEOM round 3 is proving and the lead discharges at merge.
- Parser adapters from P1-PARSE's landed theorems.
pubBytes stay opaque until R-BIND lands.
Status: target not yet established.


## Round 9 — probability-space prerequisite audit

Source base: `2841e2bfd11` on `aspis/p0-dig-20261116` (including
`ad445d697e1`). Model-only work; no Rust, emitted Lean, or existing model
source changed. The lead's pointwise-value interface supersedes the earlier
ordered-log requirement for the top join.

### Finding and stop boundary

The requested derivation of a common adversary-query byte-length limit from
transaction/proof-size limits is false for the current model interface.
`OraclePortStoredExperimentC4.lean:16-21` defines the output `Input` and
`Prover := Program Bytes State Input`; `AspisV8R19/MemoizedProgramLaw.lean:13-15`
allows `.ask` at any byte-list address. The `hq` of
`AspisR33FailureBoundModel.failure_bound40P_model` bounds only query count.
For any proposed length bound B and any fixed input, the counterexample asks
for B+1 zero bytes, discards the answer, and returns that exact input. It
satisfies hq at Q=1 for every H. Its output is unchanged, so any property or
size restriction on that output is preserved. This is a counterexample to
a bound uniform over admissible provers derived solely from output limits;
it is NOT a claim that an individual program has infinite support.

Following the false-obligation rule, the transaction-derived adversary bound
is stopped and reported, without restricting the prover or changing Q.
The other probability-space prerequisite was investigated and its exact
model-only identity proved below. The requested all-H Rust transport theorem
is not proved or asserted by this round.

### Existing oracle laws, checked by statement

Read-only host sources under `W/x6/ported-src`:

- `AspisV8R19/MemoizedProgramLaw.lean:61`: `exact_oracle_law`, for finite
  address AND reply types, averages `observe (eval (complete t H) p)` over
  uniform total H and equals `lazyMean p t observe`.
- Same file `:87`: `empty_oracle_law` gives the empty-table identity. At `:92`,
  `outcome_event_law` specializes it to an indicator. These do not directly
  instantiate with `I = Bytes`, which is an infinite type.
- `AspisV8R19/OracleFiniteSupport.lean:13-15`: `support` takes the union over
  ALL reply branches, not just one realized execution. At `:25-40`,
  restriction and renaming preserve the original program. At `:49-70`,
  `eval_restrict` and `finite_support_oracle_law` give the exact identity for
  arbitrary address types and any finite superset of program support. At
  `:72`, the average is independent of the fallback value.
- `R1AllAddressFiatShamir.lean:89-100`: `lazyMean_mono_of_eval` already uses
  that finite-support law; it compares two observables of the MODEL run.
  It does not itself turn an arbitrary total-oracle Rust predicate into
  such an observable.

Thus the model averaging lemma is already present outside
`MemoizedProgramLaw`, in `OracleFiniteSupport`. The new specialization uses
`p = AspisR33.exp D P` and exactly `failureMass`, including its private
extractor-coin mean. No event is replaced by a terminal-output-only event;
the full recorded run is retained. Every finite H on the model support is
averaged, and the fallback is universally quantified. The model's result
cannot read the fallback. This is a model identity, not the probability law
for extra emitted-verifier queries.

### New full statements and scope

All declarations below are in `lean/refine/AspisDigOracleDomain.lean`,
namespace `AspisRefine.OracleDomain`. `Bytes`, `State`, `Prover`, `Input`,
`eval`, and `lazyMean` are the existing model definitions. Empty table is
written `(fun _ => none)`.

`longQuery_eval` — `AspisDigOracleDomain.lean:17`.

```lean
theorem longQuery_eval (n : Nat) (input : Input) (H : Bytes → State) :
    eval H (longQuery n input) =
      ([(List.replicate n (0 : Fin 256), H (List.replicate n (0 : Fin 256)))], input)
```

`longQuery_budget` — `AspisDigOracleDomain.lean:21`.

```lean
theorem longQuery_budget (n : Nat) (input : Input) :
    ∀ H : Bytes → State, (eval H (longQuery n input)).1.length ≤ 1
```

`query_length_exceeds` — `AspisDigOracleDomain.lean:30`.

```lean
theorem query_length_exceeds (bound : Nat) (input : Input) :
    ∃ P : Prover,
      (∀ H : Bytes → State, (eval H P).1.length ≤ 1) ∧
      (∀ H : Bytes → State, (eval H P).2 = input) ∧
      (∀ H : Bytes → State, ∃ q a,
        (q,a) ∈ (eval H P).1 ∧ bound < q.length)
```

`no_uniform_query_length_bound` — `AspisDigOracleDomain.lean:49`.

```lean
theorem no_uniform_query_length_bound (input : Input) :
    ¬ ∃ bound : Nat, ∀ P : Prover,
      (∀ H : Bytes → State, (eval H P).1.length ≤ 1) →
      (∀ H : Bytes → State, (eval H P).2 = input) →
      ∀ (H : Bytes → State) (q : Bytes) (a : State),
        (q,a) ∈ (eval H P).1 → q.length ≤ bound
```

`program_query_length_bound` — `AspisDigOracleDomain.lean:64`.

```lean
theorem program_query_length_bound {O : Type} (P : Program Bytes State O) :
    ∃ bound : Nat, ∀ (H : Bytes → State) (q : Bytes) (a : State),
      (q,a) ∈ (eval H P).1 → q.length ≤ bound
```

`model_failure_oracle_law` — `AspisDigOracleDomain.lean:88`.

```lean
theorem model_failure_oracle_law
    (D : AspisR1.LiteralByteProtocol.Decoder) (P : Prover) (fallback : State) :
    AspisV8R19.OracleResampling.mean
      (fun H : {q // q ∈ AspisV8R19.OracleFiniteSupport.support (AspisR33.exp D P)} → State =>
        AspisR1.RawRecordedOracleExtractionMassBin.failureMass
          (eval (AspisV8R19.OracleFiniteSupport.extend
            (AspisV8R19.OracleFiniteSupport.support (AspisR33.exp D P)) H fallback)
            (AspisR33.exp D P))) =
      lazyMean (AspisR33.exp D P) (fun _ => none)
        AspisR1.RawRecordedOracleExtractionMassBin.failureMass
```

`longQuery_eval` and `longQuery_budget` compute the counterexample;
`query_length_exceeds` and `no_uniform_query_length_bound` refute the stated
uniform derivation. `program_query_length_bound` derives a different,
program-dependent bound by induction and a finite maximum over all replies;
it neither changes the model nor supplies an emitted-verifier bound.
`model_failure_oracle_law` supplies exactly the model equality described
above. All are mathematical/model theorems, not source refinement or a
composed security theorem.

Hypothesis audit: there are no new proposition-valued hypotheses or external
contracts. `n`, `bound`, `input`, H, P, D, O, and `fallback` are universally
quantified data. The length/output premises inside
`no_uniform_query_length_bound` are within the proposition being refuted,
not assumptions of a security theorem. Existing finite reply-type instances
are used. No added axiom, structure carrying a conclusion, or oracle
restriction is introduced. All six new theorems report exactly
`[propext, Classical.choice, Quot.sound]`; no emitted external appears.

### Validation and receipts

Ran `bash W/p0/env/check_env.sh` once at start: all four pinned emission
hashes matched. Checked HOLD before every compile launch; absent each time.
One lane scope at a time, `FV_CAP_G=8 bash W/fv_slot.sh DIG9-domain-N 180`,
Lean 4.36.0-rc2 `-j1 -M7000 -DElab.async=false`. The smallest and only changed
module was compiled directly. Existing model/environment objects were reused
by reference; no package build, manifest replay, Rust gate, or runtime suite
was run. No unchanged full regression was repeated.

Every compile targets
`W/p0/dig/src/AspisDigOracleDomain.lean`, output
`W/p0/dig/objs/AspisDigOracleDomain.olean.new`. Exact commands, source SHA-256,
source revision, admissions/reservations, exit, timing, RSS, swap, scope
limits, diagnostics, and complete `#print axioms` output for EVERY attempt
are preserved in `P0-DIG-R9-COMPILES.json`. Sources and replaced attempts
were retained in lane quarantine. MemoryHigh = 6 GiB, MemoryMax = 8 GiB,
MemorySwapMax = 0 for every attempt. No memory-pressure failure occurred.

| Attempt | Exit | Wall | Peak RSS KiB | Swaps | Result |
| --- | --- | --- | --- | --- | --- |
| DIG9-domain-1 | 1 | 0:06.38 | 4364400 | 0 | Diagnostic: ambiguous Byte name; replaced by Fin 256 |
| DIG9-domain-2 | 0 | 0:05.08 | 4373160 | 0 | Counterexample and program-bound proofs passed |
| DIG9-domain-3 | 1 | 0:04.76 | 4359836 | 0 | Diagnostic: wrong namespace for empty table; replaced by its definition |
| DIG9-domain-4 | 0 | 0:06.32 | 4373044 | 0 | Final module and all six axioms audits passed |

Failed-attempt `sorryAx` diagnostics are not accepted evidence. The final
successful source and its audits contain none. No formal release or full
closure replay is claimed.

### Remaining top-join obligations and next deliverable

Do not infer a uniform adversary-query length limit from transaction limits.
A possible repair to route (a), requiring lead reconciliation with the stated
prerequisite, is to use the derived finite support of the particular model
program and union it with a derived domain for the emitted verifier's
queries. The latter domain, its dependence on the prover's possible outputs,
and total-oracle restriction/extension independence for the Rust event still
need proofs. A model-only support with a fixed fallback does not establish
the requested all-H Rust probability law; this round does not use it that
way. Route (b) remains the stated fallback. No repair has been silently
substituted for the requested theorem.

For either route the eventual transport must quantify all determinism inputs
(account state, clock/slot where reached, compiled ids, instruction layout)
unless already included in the public model input. Its permitted acceptance
premise is the pointwise `RustAccepts H input → ModelAccepts H input` for
EVERY H and input. Its failure observable must refer to the same statement
that settles, with the parser/adapter correspondence and statement validity
join discharged by their lanes. It must preserve the model's Q, and cannot
exclude or condition oracle outcomes. Private extractor coins in
`failureMass` must remain part of the averaging. No acceptance join or
settlement-event identification is established here. Campaign outcomes and
per-submission call-count charging remain S3 obligations.

The deployed hash-value contract and the assumption that SHA-256 behaves as
a uniformly random function on the eventual derived finite domain are
distinct. The latter is the random-oracle assumption of the top security
statement; neither this model law nor the digest refinement proves it.

Next deliverable: lead reconciliation of the false transaction-derived
adversary limit, followed by a derived domain covering the emitted predicate
as well as the model and the actual all-H transport. No public-input,
settlement, or oracle hypotheses were strengthened in this round.
Status: target not yet established.

## Round 10 — program-dependent domain and acceptance transport

The lead's round-10 ruling supersedes the uniform adversary-length prerequisite.
The adopted domain is all byte strings of length at most
`max (adversaryLength P) verifierLength`. `adversaryLength P` is defined as the
maximum length in the finite support of P, across **all** reply branches.
It is a property derived from P, with no query-length premise on P. The original
P and Q are retained. This round does not change Rust, emission, or model sources.

### Established claims and precise remaining boundary

`AspisDigLengthDomain.lean` proves the following model results. Its conservative
`verifierLength = 131072` is the selected model address cap. `bounded_rename`
proves the length bound from the address representation. `rows_bounded` uses
`ScheduleRun.bounded_eq` and `Operations.run_eq` to cover every row 0–39,
including the public initialization, row-26 reseed, row-31 paired queries,
row-33 computed message, and final certificate rows. This is a bound on the
entire potential support, stronger than a bound only on a realized log.
`decision_bounded` adds the terminal Merkle program under the explicitly
permitted `MerkleFact_inputLength`. `verifier_bounded` covers the complete
**model** verifier. `experiment_bounded` also covers canonicalization, recording,
word enrichment, and repeated model verification, without adding a length
restriction on the adversary. `experiment_domain` proves that this support
lies in the adopted length domain.

`AspisDigTransport.lean` proves the requested conditional comparison with
abstract Rust acceptance. `ModelAccepts` is exactly evaluation of the unchanged
R33 effectful model verifier on the input, not a new acceptance condition.
`verifier_erasure` proves whole model program equality for erased-message
agreement, including computed row 33 and terminal Merkle calls.
`experiment_acceptance` consequently identifies exp's acceptance bit with
ModelAccepts on the original adversary output; canonicalization is discharged,
not assumed. `transport` averages the Rust-acceptance-and-extractor-failure
indicator over independent uniform total H on the entire length domain,
including the existing fresh private extractor coins. Pointwise refinement
bounds this by the unchanged `failureMass`, and the finite-support law reused
in round 9 identifies its average with
`lazyMean (AspisR33.exp D P) emptyTable failureMass` exactly. No H in that finite
domain is filtered, conditioned on acceptance, or assigned a special answer.
The outside-domain fallback is arbitrary and universally quantified.
`same_query_budget` retains exactly the existing Q+1111 first-read charge;
the length constant is not added to Q.

`settling_statement` proves that the public statement in the recorded extractor
run is exactly `(eval H P).2.statement`, the statement of the input passed to
RustAccepts. Thus the failure observable concerns the settling statement.
The observable is the existing extractor's failure on the complete recorded
run, not a new terminal-output-only event. Identifying the actual accepted
settlement and the model statement remains part of the source refinement
premise, to be discharged by the acceptance/parser/adapter lanes.

`AspisDigRequestLengths.lean` proves local source-helper lengths from the
emitted transcript request constructors: squeeze/advance 33, opening reseed
62, absorb `38 + payload.length`, and public initialization
`75 + public.length`. A public slice of length at most 1524 (hence either
1520 or 1524 after R-BIND) fits 131072; a payload slice of length at most
55815 fits it too. Selected model messages give the sharper absorb bound
3751. These equations hold for every H because the input lengths do not
depend on digest reply values. They reuse the exact emitted request-byte
identities, rather than unfolding large sampler computations.

**Task 1 is partial on the emitted side.** These local request constructors
and the previous supplier theorems do not prove that every digest call reached
by full `verify_hooked` belongs to that bounded inventory on every bounded
input. `ScheduleRun.schedule_dig_value` explicitly leaves parser, early-return,
and arithmetic control-flow correspondence separate. Its statement cannot
be promoted to a trace theorem for `verify_hooked`. This round introduces no
whole-verifier trace/length hypothesis to conceal that obligation. The pending
Merkle hypothesis below covers only the model Merkle program; it is not a
hypothesis about all emitted calls. Consequently 131072 is proved here for
the model and the listed emitted transcript request shapes, but is not yet
established as L_ver for the full emitted path. Account images being fixed
size does not by itself discharge this control-flow proof. The conditional
transport inequality itself compiles independently of this missing emitted
length theorem, but its application as the full source experiment's finite
oracle-domain interpretation still needs that theorem.

### Hypotheses and universal inputs

The only retained top-level proposition-valued hypotheses of `transport` are:

- `MerkleFact_inputLength`: for every model Parsed p and every query vector q,
  every potential query of `AspisOneTx.verifyMergedAll p q` has length at most
  131072. This is precisely the pending Merkle input-length fact permitted by
  the round-10 brief. It is a Prop-valued definition, not an axiom, and is
  restricted to the terminal Merkle subprogram. P1-MERKLE must discharge it.
- `refines`: for **every** context, total byte oracle H, and Input,
  `RustAccepts context H input → ModelAccepts D H input`. This is exactly the
  abstract acceptance-refinement implication requested by the brief. No
  accepted-oracle subset or extra successful-run premise is added.

Context is a universally quantified arbitrary type and value. In the eventual
source instance it must include all account state and account images,
clock/slot values where read, compiled program/account ids, and instruction
layout, plus any other determinism input not already in Input. No context is
fixed to a fixture. D, P, H, input, context, and fallback are universal data.
Model Input contains statement, proof, and stored bytes. P has no query-length
hypothesis. Q and its original query-count premise occur only in
`same_query_budget`, not in the finite-domain or transport proofs.

Generic helper premises (`hp`, `hf`, `same`, and length inequalities) are
explicit local induction/composition preconditions, not additional premises
of the security transport. `absorb_bounded` has the caller obligation
`payload.val.length ≤ 55815`; `public_bounded` has
`pub.length ≤ 1524`. These local preconditions are not asserted discharged
for all full-verifier call sites. No external contract is used by the new
proofs. All accepted axioms audits contain only propext, Classical.choice,
and Quot.sound (some length results use only propext and Quot.sound).

### Full statements, locations and classification

The following are the complete new theorem statements; definitions and proof
bodies are in the named source files. LengthDomain and Transport are model/
mathematical results, not full source refinements. RequestLengths contains
local source-helper results and their model frame consequences. None is a
complete frozen-artifact security theorem.

`adversary_bounded` — `lean/refine/AspisDigLengthDomain.lean:25`.

```lean
theorem adversary_bounded (P : Prover) : Bounded (adversaryLength P) P
```

`bounded_done` — `lean/refine/AspisDigLengthDomain.lean:29`.

```lean
theorem bounded_done {O : Type} (n : Nat) (o : O) : Bounded n (.done o)
```

`bounded_bind` — `lean/refine/AspisDigLengthDomain.lean:32`.

```lean
theorem bounded_bind {A B : Type} (n : Nat) (p : Program Bytes State A)
    (f : A → Program Bytes State B) (hp : Bounded n p)
    (hf : ∀ a, Bounded n (f a)) : Bounded n (bind p f)
```

`bounded_mono` — `lean/refine/AspisDigLengthDomain.lean:51`.

```lean
theorem bounded_mono {O : Type} {n m : Nat} (h : n ≤ m)
    {p : Program Bytes State O} (hp : Bounded n p) : Bounded m p
```

`bounded_record` — `lean/refine/AspisDigLengthDomain.lean:55`.

```lean
theorem bounded_record {O : Type} (n : Nat) (p : Program Bytes State O)
    (hp : Bounded n p) : Bounded n (OracleProgramRecording.record p)
```

`bounded_rename` — `lean/refine/AspisDigLengthDomain.lean:74`.

```lean
theorem bounded_rename {O : Type} (p : Program (Addr SelectedTranscriptParams.L) State O) :
    Bounded verifierLength (rename Addr.toBytes p)
```

`rows_bounded` — `lean/refine/AspisDigLengthDomain.lean:88`.

```lean
theorem rows_bounded (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (pf : LiteralByteProtocol.Proof) (k i : Nat) (P : LiteralTranscript.Prefix) :
    Bounded verifierLength (AspisR33.rowsR33 (AspisR33.pr D) stored pf k i P)
```

`decision_bounded` — `lean/refine/AspisDigLengthDomain.lean:99`.

```lean
theorem decision_bounded (MerkleFact_inputLength : MerkleFact_inputLength)
    (stored : Bytes) (tr : RawCutTranscriptRun.ErasedPrefix)
    (m : RawCutTranscriptRun.ErasedMessage) :
    Bounded verifierLength (AspisR33.dV_aspisR33 stored tr m)
```

`verifier_bounded` — `lean/refine/AspisDigLengthDomain.lean:110`.

```lean
theorem verifier_bounded (MerkleFact_inputLength : MerkleFact_inputLength)
    (D : LiteralByteProtocol.Decoder) (input : Input) :
    Bounded verifierLength (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)
```

`experiment_bounded` — `lean/refine/AspisDigLengthDomain.lean:121`.

```lean
theorem experiment_bounded (MerkleFact_inputLength : MerkleFact_inputLength)
    (D : LiteralByteProtocol.Decoder) (P : Prover) :
    Bounded (lengthLimit P) (AspisR33.exp D P)
```

`mem_domain` — `lean/refine/AspisDigLengthDomain.lean:147`.

```lean
theorem mem_domain (n : Nat) (q : Bytes) : q ∈ domain n ↔ q.length ≤ n
```

`experiment_domain` — `lean/refine/AspisDigLengthDomain.lean:157`.

```lean
theorem experiment_domain (MerkleFact_inputLength : MerkleFact_inputLength)
    (D : LiteralByteProtocol.Decoder) (P : Prover) :
    support (AspisR33.exp D P) ⊆ domain (lengthLimit P)
```

`verifier_erasure` — `lean/refine/AspisDigTransport.lean:20`.

```lean
theorem verifier_erasure (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (pub : LiteralTranscript.Public) (pf pf' : LiteralByteProtocol.Proof)
    (same : ∀ i, LiteralTranscript.erase (pf' i) = LiteralTranscript.erase (pf i)) :
    AspisR33.Decision.verifier D stored (AspisR33.dV_aspisR33 stored) pub pf' =
      AspisR33.Decision.verifier D stored (AspisR33.dV_aspisR33 stored) pub pf
```

`experiment_acceptance` — `lean/refine/AspisDigTransport.lean:59`.

```lean
theorem experiment_acceptance (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) :
    (eval H (AspisR33.exp D P)).2.2 = true ↔ ModelAccepts D H (eval H P).2
```

`settling_statement` — `lean/refine/AspisDigTransport.lean:72`.

```lean
theorem settling_statement (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) :
    (eval H (AspisR33.exp D P)).2.1.1 = (eval H P).2.statement
```

`transport` — `lean/refine/AspisDigTransport.lean:91`.

```lean
theorem transport {Context : Type}
    (RustAccepts : Context → (Bytes → State) → Input → Prop)
    (D : LiteralByteProtocol.Decoder) (P : Prover)
    (MerkleFact_inputLength : LengthDomain.MerkleFact_inputLength)
    (refines : ∀ context H input, RustAccepts context H input → ModelAccepts D H input)
    (context : Context) (fallback : State) :
    mean (fun H : {q // q ∈ domain (lengthLimit P)} → State =>
      rustFailureMass RustAccepts context D P
        (extend (domain (lengthLimit P)) H fallback)) ≤
      lazyMean (AspisR33.exp D P) (fun _ => none)
        RawRecordedOracleExtractionMassBin.failureMass
```

`same_query_budget` — `lean/refine/AspisDigTransport.lean:124`.

```lean
theorem same_query_budget (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) :
    FS.firstReads (fun _ => none)
      (eval H (AspisR33.exp D P)).1 ≤ Q+1111
```

`arrayBytes_length` — `lean/refine/AspisDigRequestLengths.lean:12`.

```lean
theorem arrayBytes_length (state : DigestBytes) : (Transcript.arrayBytes state).length = 32
```

`tagged_length` — `lean/refine/AspisDigRequestLengths.lean:15`.

```lean
theorem tagged_length (state : DigestBytes) (tag : U8) :
    (flatten (Transcript.taggedParts state tag)).length = 33
```

`start_length` — `lean/refine/AspisDigRequestLengths.lean:20`.

```lean
theorem start_length (state : DigestBytes) (variant : Transcript.Variant) :
    (flatten (Transcript.newParts state variant)).length = 62
```

`absorb_length` — `lean/refine/AspisDigRequestLengths.lean:25`.

```lean
theorem absorb_length (s : State) (row : U8) (payload : Slice U8) :
    (flatten (Transcript.absorbParts ⟨bytesOf s, ()⟩ row payload)).length =
      38 + payload.val.length
```

`absorb_bounded` — `lean/refine/AspisDigRequestLengths.lean:34`.

```lean
theorem absorb_bounded (s : State) (row : U8) (payload : Slice U8)
    (h : payload.val.length ≤ 55815) :
    (flatten (Transcript.absorbParts ⟨bytesOf s, ()⟩ row payload)).length ≤
      LengthDomain.verifierLength
```

`public_length` — `lean/refine/AspisDigRequestLengths.lean:43`.

```lean
theorem public_length (pub : Bytes) (root : State) :
    (RawTranscriptFrameBytes.publicInit pub root).length = 75 + pub.length
```

`public_bounded` — `lean/refine/AspisDigRequestLengths.lean:49`.

```lean
theorem public_bounded (pub : Bytes) (root : State) (h : pub.length ≤ 1524) :
    (RawTranscriptFrameBytes.publicInit pub root).length ≤ LengthDomain.verifierLength
```

`model_absorb_bounded` — `lean/refine/AspisDigRequestLengths.lean:57`.

```lean
theorem model_absorb_bounded (s : State) (row : Nat) (m : SelectedTranscriptParams.Message) :
    (RawTranscriptFrameBytes.absorb s row m.val).length ≤ 3751
```

### Validation, reused evidence, and source identity

Ran `bash W/p0/env/check_env.sh` once at start; all four pinned emission
SHA-256 checks matched. HOLD was absent at every compile launch, checked
immediately before each scope. Each compile used a fresh attempt name and
`FV_CAP_G=8 bash W/fv_slot.sh <attempt> 180 env LEAN_PATH=W/p0/dig/objs:$(cat W/p0/lead/lean_path_verifier.txt) /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -o W/p0/dig/objs/<module>.olean.new W/p0/dig/src/<module>.lean`.

The smallest new module LengthDomain compiled first; Transport and
RequestLengths were checked only after it passed. All scopes ran sequentially.
Every scope had MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. No memory
pressure failure occurred. Dependencies were reused by reference on the
verifier-only environment path; no object tree was copied. Sources replaced
on the host were retained in lane quarantine. Lane footprint was 22 MiB at
handoff. No package build, full manifest replay, Rust gate, or runtime suite
was launched. The existing sampler/supplier proofs and round-9 finite-support
law were reused, not replayed unchanged.

`P0-DIG-R10-COMPILES.json` preserves **every** attempt's exact argv/LEAN_PATH,
source hash, exit, wall time, peak RSS, swaps, limits, admission/reservation
state, scope timing, memory events, full diagnostics and full axioms output.
Source revision is `f0009e3303745f3c863e0562bf0b47906abb8d30` plus each
attempt's source hash. This is focused cached-object validation, not a formal
release replay. Final sources and hashes:

| Module | SHA-256 |
| --- | --- |
| AspisDigLengthDomain | cac4f472161b8277a2d4dcf78229802430999a5101f6396fdaa312ec6e19a027 |
| AspisDigTransport | 0f56d496fd0d9e5430fe830bf507c830d115a698037cc0565eeec0e5cf66171c |
| AspisDigRequestLengths | cb27d283fab265592eda6a76b35144575b45767cbdfda27ffdf26273d5f3a23e |

| Attempt | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | --- | --- | --- |
| DIG10-length-1 | 1 | 0:05.38 | 4393408 | 0 |
| DIG10-length-2 | 1 | 0:06.52 | 4392652 | 0 |
| DIG10-length-3 | 1 | 0:04.82 | 4391524 | 0 |
| DIG10-length-4 | 1 | 0:05.30 | 4392236 | 0 |
| DIG10-length-5 | 1 | 0:04.39 | 4392016 | 0 |
| DIG10-length-6 | 1 | 0:04.53 | 4392256 | 0 |
| DIG10-length-7 | 0 | 0:04.68 | 4402900 | 0 |
| DIG10-length-8 | 0 | 0:07.92 | 4408056 | 0 |
| DIG10-requests-1 | 1 | 0:05.70 | 4372004 | 0 |
| DIG10-requests-2 | 0 | 0:03.67 | 4399984 | 0 |
| DIG10-transport-1 | 1 | 0:03.23 | 4387112 | 0 |
| DIG10-transport-2 | 1 | 0:06.36 | 4387168 | 0 |
| DIG10-transport-3 | 1 | 0:04.29 | 4374356 | 0 |
| DIG10-transport-4 | 0 | 0:05.64 | 4384596 | 0 |

Failed attempts were elaboration/style-linter diagnostics, not mathematical
counterexamples or memory failures. Length attempts 1–5 corrected name
resolution, address-list projections, finite-domain witnesses, and explicit
support-membership proofs. Attempt 6 had valid kernel proofs but the
constructor-name style linter exceeded recursion depth traversing State's
large finite type. Attempt 7 disabled that one style linter; attempt 8 removed
an unnecessary local DecidableEq instance to retain the existing model's
firstReads instance. No kernel check or axioms audit was disabled. Transport
attempts 1–3 corrected namespaces, the DecidableEq mismatch, bind unfolding,
and the final definitional projection. Request attempt 1 corrected a length
projection's syntax. Complete diagnostics are retained in the JSON. Failed
attempt `sorryAx` reports are not accepted evidence. Final LengthDomain-8,
Transport-4 and RequestLengths-2 all exit 0 and all new top-theorem audits
contain only the accepted three logical axioms (or a subset).

### Next deliverable

Discharge the emitted full-path request inventory: every reached digest call
of bounded-input `verify_hooked`, including malformed-input/early-return
paths, must be assigned its proven bounded request shape. Connect the
existing supplier equations to each reached transcript call; instantiate the
Merkle leaf/node bounds from P1-MERKLE and prove coverage of those source
calls. Then establish the emitted predicate's dependence only on this finite
domain and instantiate the universal acceptance-refinement premise. The
model bound, exact finite averaging transport, unchanged Q, and settling
statement identity are available now; the complete emitted L_ver and source
acceptance instance remain open.
Status: target not yet established.


## Round 11 — arbitrary extensions and discharged model Merkle lengths

### Result and scope correction

`Transport.transport` now quantifies over an arbitrary function
`g : Bytes → State`. `Extension.extendWith s h g` answers a query in `s`
from the sampled total table `h`, and every query outside `s` from `g`.
`Transport.transport_constant` retains the previous constant-fallback form
as a corollary, with the model Merkle length premise discharged.

`LengthDomain.MerkleFact_inputLength` was a **model-side** fact about
`AspisOneTx.verifyMergedAll`, not a fact about the emitted verifier. It is
now a theorem from the unchanged model definitions, not a Prop-valued
assumption. Every selected leaf input has length at most 514 (two tag bytes,
at most 480 packed bytes and at most 32 salt bytes); every binary node input
has length exactly 65 by `BinMerkle32Path.nodeInput_length`. Structural
induction covers every leaf reply branch, duplicate rejection, short sibling
rejection, every level, the merged-slot guards, and tree short-circuiting.
This holds for **all** `Parsed` values, including short wires; no parse-success,
acceptance, canonical-input, or oracle-outcome premise was added. The bound
131072 is unchanged. The fact is propagated through `decision_bounded`,
`verifier_bounded`, `experiment_bounded`, and `experiment_domain`, which now
have no Merkle premise.

This supersedes Round 10's “Next deliverable” paragraph: full emitted
`verify_hooked` digest-call coverage is **optional**, a stronger presentation
that would make the emitted verifier's own queries uniform too. It is not
required for this bound and was not pursued in Round 11. Emitted queries
outside the finite model domain are answered by arbitrary `g`. The required
next source deliverable is the concrete pointwise acceptance implication
for every total oracle and every relevant input/context, using the pinned
emission. This round proves model length and probability transport facts;
it does not instantiate that source-refinement premise or establish the
release security target.

### Statement-level quantifiers and assumptions

For every adversary program `P`, and for every fixed extension `g`, the
upper bound is the **same**
`lazyMean (AspisR33.exp D P) (fun _ => none) failureMass`.
It has no dependence on `g` or on the finite domain. The selected domain
remains all byte strings of length at most
`max (adversaryLength P) 131072`; it contains every branch of the model
experiment. `finite_support_extension_law` also holds for every finite
superset of a program's support, with the same lazyMean. The table average
ranges over every total table on the domain. No oracle outcome is excluded
or conditioned. The pointwise comparison is made for every total oracle,
before taking the mean. Replacing `g` outside model support preserves the
**entire model view**, including the ordered query/reply log, not just its
acceptance bit. The emitted predicate is not required to be independent of
`g`.

The sole source-refinement hypothesis of `transport` is the unchanged
`refines : ∀ context H input, RustAccepts context H input → ModelAccepts D H input`.
It is the named pointwise bridge requested by the brief, and remains an
uninstantiated interface, not a new trust assumption or a discharged source
proof. `RustAccepts`, `Context`, `D`, `P`, `context`, and `g` are universally
quantified parameters. No external contract or `PlatformWord64` premise is
used. The existing `same_query_budget` and `settling_statement` statements
are unchanged: the same `P`, the same adversary budget `Q`, model first-read
charge `Q+1111`, and the same public statement. They were audited again as
part of compiling the changed transport module.

Before (Round 10): `transport` took
`(MerkleFact_inputLength : LengthDomain.MerkleFact_inputLength)` and
`(fallback : State)`, then averaged the failure event under
`extend (domain (lengthLimit P)) H fallback`.
After: it takes no Merkle length premise and takes `(g : Bytes → State)`,
then averages the same event under `extendWith (domain (lengthLimit P)) H g`.
The decoder, adversary, event, carriers, settling statement, lazyMean, and
query-count accounting are unchanged. The constant form follows by
`g := fun _ => fallback`. No model or emitted source definition was modified.

### Full new and changed theorem statements

All declarations below are model/helper results or conditional probability
transport results, not a complete emitted verifier refinement. Arguments
that express `Bounded`, support containment, or a request-length bound in
the generic compositional helpers are local mathematical premises discharged
in the concrete model theorem. The finite-support premises in the extension
helpers are discharged by `experiment_domain` in `transport`.

`bounded_ask` — `lean/refine/AspisDigLengthDomain.lean:95`.

```lean
theorem bounded_ask {O : Type} (n : Nat) (q : Bytes)
    (next : State → Program Bytes State O) (hq : q.length ≤ n)
    (hn : ∀ a, Bounded n (next a)) : Bounded n (.ask q next)
```

`merkle_level_bounded` — `lean/refine/AspisDigLengthDomain.lean:106`.

```lean
theorem merkle_level_bounded (fuel : Nat) (live : Live) (nodes : Bytes) :
    Bounded verifierLength (runLevel fuel live nodes)
```

`merkle_levels_bounded` — `lean/refine/AspisDigLengthDomain.lean:140`.

```lean
theorem merkle_levels_bounded (h : Nat) (live : Live) (nodes : Bytes) :
    Bounded verifierLength (runLevels h live nodes)
```

`merkle_leaf_length` — `lean/refine/AspisDigLengthDomain.lean:151`.

```lean
theorem merkle_leaf_length (p : OraclePortCompactDraft.Parsed) (kind pos : Nat) :
    (OraclePortSelectedDraft.leaf p kind pos).length ≤ 514
```

`merkle_leaves_bounded` — `lean/refine/AspisDigLengthDomain.lean:171`.

```lean
theorem merkle_leaves_bounded (p : OraclePortCompactDraft.Parsed)
    (q : Fin 22 → Fin 262144) (kind : Nat) (ps : List Nat) (rev : Live) :
    Bounded verifierLength (hashLeaves p q kind ps rev)
```

`MerkleFact_inputLength` — `lean/refine/AspisDigLengthDomain.lean:193`.

```lean
theorem MerkleFact_inputLength (p : OraclePortCompactDraft.Parsed)
    (q : Fin 22 → Fin 262144) :
    Bounded verifierLength (AspisOneTx.verifyMergedAll p q)
```

`decision_bounded` — `lean/refine/AspisDigLengthDomain.lean:233`.

```lean
theorem decision_bounded (stored : Bytes) (tr : RawCutTranscriptRun.ErasedPrefix)
    (m : RawCutTranscriptRun.ErasedMessage) :
    Bounded verifierLength (AspisR33.dV_aspisR33 stored tr m)
```

`verifier_bounded` — `lean/refine/AspisDigLengthDomain.lean:243`.

```lean
theorem verifier_bounded (D : LiteralByteProtocol.Decoder) (input : Input) :
    Bounded verifierLength (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)
```

`experiment_bounded` — `lean/refine/AspisDigLengthDomain.lean:253`.

```lean
theorem experiment_bounded (D : LiteralByteProtocol.Decoder) (P : Prover) :
    Bounded (lengthLimit P) (AspisR33.exp D P)
```

`experiment_domain` — `lean/refine/AspisDigLengthDomain.lean:288`.

```lean
theorem experiment_domain (D : LiteralByteProtocol.Decoder) (P : Prover) :
    support (AspisR33.exp D P) ⊆ domain (lengthLimit P)
```

`extendWith_constant` — `lean/refine/AspisDigExtension.lean:16`.

```lean
theorem extendWith_constant (s : Finset Bytes) (h : {q // q ∈ s} → State)
    (fallback : State) : extendWith s h (fun _ => fallback) = extend s h fallback
```

`eval_extendWith` — `lean/refine/AspisDigExtension.lean:21`.

```lean
theorem eval_extendWith {O : Type} (p : Program Bytes State O)
    (s : Finset Bytes) (hs : support p ⊆ s) (h : {q // q ∈ s} → State)
    (g : Bytes → State) (fallback : State) :
    eval (extendWith s h g) p = eval (extend s h fallback) p
```

`finite_support_extension_law` — `lean/refine/AspisDigExtension.lean:32`.

```lean
theorem finite_support_extension_law {O : Type} (p : Program Bytes State O)
    (s : Finset Bytes) (hs : support p ⊆ s) (g : Bytes → State)
    (observe : View Bytes State O → ℚ) :
    mean (fun h : {q // q ∈ s} → State => observe (eval (extendWith s h g) p)) =
      lazyMean p (fun _ => none) observe
```

`transport` — `lean/refine/AspisDigTransport.lean:93`.

```lean
theorem transport {Context : Type}
    (RustAccepts : Context → (Bytes → State) → Input → Prop)
    (D : LiteralByteProtocol.Decoder) (P : Prover)
    (refines : ∀ context H input, RustAccepts context H input → ModelAccepts D H input)
    (context : Context) (g : Bytes → State) :
    mean (fun H : {q // q ∈ domain (lengthLimit P)} → State =>
      rustFailureMass RustAccepts context D P
        (extendWith (domain (lengthLimit P)) H g)) ≤
      lazyMean (AspisR33.exp D P) (fun _ => none)
        RawRecordedOracleExtractionMassBin.failureMass
```

`transport_constant` — `lean/refine/AspisDigTransport.lean:123`.

```lean
theorem transport_constant {Context : Type}
    (RustAccepts : Context → (Bytes → State) → Input → Prop)
    (D : LiteralByteProtocol.Decoder) (P : Prover)
    (refines : ∀ context H input, RustAccepts context H input → ModelAccepts D H input)
    (context : Context) (fallback : State) :
    mean (fun H : {q // q ∈ domain (lengthLimit P)} → State =>
      rustFailureMass RustAccepts context D P
        (extend (domain (lengthLimit P)) H fallback)) ≤
      lazyMean (AspisR33.exp D P) (fun _ => none)
        RawRecordedOracleExtractionMassBin.failureMass
```

### Validation and evidence

Ran `bash W/p0/env/check_env.sh` once at round start: all four pinned
verifier/Pool source hashes matched. The only model files read were the
read-only `W/x6/ported-src` definitions; compiled dependencies were reused
from the verifier environment. HOLD was checked immediately before every
compile launch and was absent. Each compile used a fresh attempt name,
ran sequentially, and used the exact command pattern:

```text
FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 180 env LEAN_PATH=W/p0/dig/objs:$(cat W/p0/lead/lean_path_verifier.txt) /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -o W/p0/dig/objs/MODULE.olean.new W/p0/dig/src/MODULE.lean
```

The smallest changed model length module passed first, then the independent
new extension helper, then dependent Transport. Every scope used
MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0; the wrapper recorded host
admission/reservation state. No memory pressure failure occurred. Sources
and objects replaced on the host were retained under the lane's quarantine;
new sources were written to `.new` then renamed. Final lane footprint was
23 MiB, below 3 GB. No object tree was copied.
No package build, full manifest/release replay, runtime/adversarial suite,
Rust gate, or unchanged dependency regression was launched. Prior transcript,
sampler, finite-support, model R33 and emission evidence was reused.

`P0-DIG-R11-COMPILES.json` records every attempt's exact target and argv,
LEAN_PATH, source hash, base source revision, exit, wall, peak RSS, swaps,
limits, admission log, cgroup peak/events, diagnostics, and full `#print axioms`
output. Source identity is base revision
`60dfe276658c05d0606e5692d92f19757f249512` plus the exact per-attempt source hash.
This is focused cached-object validation, not a formal release replay.

| Attempt | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | --- | --- | --- |
| DIG11-extension-1 | 0 | 0:01.60 | 4378556 | 0 |
| DIG11-length-1 | 1 | 0:01.95 | 4405144 | 0 |
| DIG11-length-2 | 1 | 0:02.02 | 4399404 | 0 |
| DIG11-length-3 | 1 | 0:02.09 | 4406268 | 0 |
| DIG11-length-4 | 0 | 0:02.08 | 4414840 | 0 |
| DIG11-transport-1 | 0 | 0:01.85 | 4402420 | 0 |

Length attempts 1–3 were elaboration failures, not counterexamples or memory
failures. Attempt 1 exposed a match/conditional split mismatch and a tactic
sequencing error in the leaf proof. Attempt 2 tested a local recursion-depth
increase and zeta simplification; this did not fix the split mismatch.
Attempt 3 fixed the leaf tactic sequence and printed the residual level
case, identifying that the first split was the inner list match, not the
conditional. Attempt 4 replaced that approach with explicit list cases and
a named bounded node-continuation step. The final source uses no increased
recursion limit, no trace diagnostics, and no concrete tree normalization.
Failed-attempt `sorryAx` diagnostics are not accepted evidence.

Final accepted audits: LengthDomain-4 (all 18 printed declarations),
Extension-1 (all 3), Transport-1 (all 6), each exit 0. Every printed theorem
has only `propext`, `Classical.choice`, `Quot.sound`, or a subset. No emission
external axiom appears, so no additional trust row is required.

| Final module | SHA-256 |
| --- | --- |
| AspisDigLengthDomain | bc1396385a7beb27c0bd71200efd46f12d26409cd82cd067ed17914d00cbaf97 |
| AspisDigExtension | 20c8bb39a4c0d1fc5f4a41b1815610377befb5b906f8a69d8a93f236acd714b1 |
| AspisDigTransport | 0942dc4f1f1f4da2fbdea2cdc60dc16c7614598f9948a7a0cd3a30b8e5a801db |

### Remaining blocker and next deliverable

The transport theorem is ready for a concrete proof of its universal
pointwise acceptance-refinement premise for the pinned emitted verifier.
That instance remains open. Full emitted digest-call coverage is optional
and not a blocker for this bound. No host-only finding was needed this round.
Status: target not yet established.

## Lead review of rounds 9-11 (zk-11, 16 November 2026)

Accepted. The transport theorem of the top join (plan item 18, route (a)) is proved at model level.
- The adversary's query length is program-dependent, with a counterexample to the transaction-derived version; the plan is corrected in research cd559c6ffd6.
- The finite-support averaging equality holds for AspisR33.exp and failureMass.
- The model verifier's queries are bounded by 131072, with MerkleFact_inputLength proved from the model.
- `transport` (AspisDigTransport.lean:93): for every adversary program P and every answer function g outside the domain max(L_adv(P), 131072), the mean of the Rust failure mass is at most lazyMean (AspisR33.exp D P) emptyTable failureMass. Q is the same, and no oracle outcome is excluded or conditioned.
The single remaining premise is the pointwise implication RustAccepts -> ModelAccepts, which the acceptance join (item 17) supplies. Coverage of the emitted digest calls is optional for this bound, and is now pursued for S3 accounting.
Status: target not yet established.


## Round 12 — S3 campaign call-count accounting

### Result and scope

**S3 for the emitted verifier remains open.** This round proves the explicit
40-row transcript schedule costs at most **136** requests and the unchanged
three-tree merged Merkle model costs at most **1,254** requests, for every
oracle and every model input, including rejected model executions. Their
sequential composition costs at most **N = 1,390**. It also proves uniform
budgets for the existing bind-by-bind transcript source reifications,
including their failing and aborting sampler continuations.

This is a model count theorem plus local source-helper count theorems. It
is not the requested all-input count theorem for emitted `verify_hooked`.
No successful-parse, accepted-proof, sampler-success, fixed oracle outcome,
account validity, message-content, native/model arithmetic equality, or
platform-width assumption is added to the count theorems. The entry-domain
claim cannot yet be charged as a proved emitted-verifier cost bound.

### Explicit derivation

One call means one invocation of `Digest32.digest` or `digest_into`; duplicate
inputs are charged repeatedly. Model `count H p` is `(eval H p).1.length`,
not the support cardinality or the number of supplied sibling words.

| Transcript rows | Budget per row | Subtotal | Explanation |
| --- | --- | --- | --- |
| 0 | 4 | 4 | public initialization plus absorb, squeeze, advance |
| 1–25 | 3 | 75 | absorb, squeeze, advance |
| 26 | 4 | 4 | ordinary triple plus reseed |
| 27–30 | 3 | 12 | ordinary triples |
| 31 | 17 | 17 | absorb plus eight squeeze/advance pairs |
| 32–39 | 3 | 24 | ordinary triples; resume at row 33 costs zero |
| Total | | **136** | |

This is an upper bound even for the schedule's nonstandard message
constructors: the invalid constructor path has one query. The row suppliers
are arbitrary at the cost layer. The earlier supplier table is reused for
identifying intended bytes; no supplier byte equality is needed to count
these schedule operations. The present theorem does not assert that every
emitted control path follows this schedule.

For each of the three trees, every one of the 22 positions can issue a leaf
hash, including duplicate positions. `merkle_level_count` proves directly
that a level with fuel `f` issues at most `f` parent hashes and returns at
most `f` live parents. `runLevels` supplies the current frontier length as
fuel, so induction proves at most `height * initial_live.length` hashes.
Thus each of levels 0–17 costs at most 22, giving 396 parent hashes per tree.
Short sibling input exits before its hash; duplicate-leaf mismatch and all
other model guards preserve their issued prefix. Each tree costs at most
22 + 18*22 = 418, and three short-circuited trees cost at most 1,254.
The final sum is 136 + 3*(22 + 18*22) = **1,390**.

P1-MERKLE's host `AspisMerkleCounting.lean` was inspected. Its `nodeCount`
counts supplied siblings, as confirmed by `runLevels_exact_bytes`; that
number alone is not the parent hash count because occupied sibling pairs
also hash. The mutable emitted traversal join has not landed in that result.
This round supplies the requested alternative with the exact shape:

```lean
AspisRefine.CallCount.MerkleFact_nodeCount
  (H : Oracle) (p : OraclePortCompactDraft.Parsed)
  (q : Fin 22 → Fin 262144) :
  count H (AspisOneTx.verifyMergedAll p q) ≤ 1254
```

It concerns the existing `AspisOneTx.verifyMergedAll` definition, without
changing that model or presuming a source refinement.

### Campaign interface and observable determinism

`submissionCharge {Input : Type} (_ : Input) : Nat := 1390` is a function of
the input alone, constant over both inputs and H. Its carrier can include
proof bytes, public bytes, program ids, account images and runtime state.
`schedule_merkle_count` proves the model schedule-plus-trees composition is
bounded by this charge for any input carrier and any oracle. Queries for
the Merkle stage may depend on the observed transcript prefix.
`campaign_charge` proves summing the charge over any submission list gives
1390 times its length. There is no acceptance filter: a submission receives
the same conservative charge whether it accepts, rejects, or terminates
with an error. Applying that charge to the actual emitted campaign still
requires the missing all-input source cost join; it is not a premise silently
assumed here.

At the level of the emitted Lean, fixing H, the inputs, and state (including
the values exposed by account/runtime external functions) fixes the pure
`Result` computation. In particular the accept/reject result and error code
are deterministic. The emitted handler `r1_pool_adapter.process` returns
`Option (Array U8 792)`; the constructed output bytes and the choice to return
`none`/`some` are likewise deterministic. The entry at Funs.lean:37948 calls
`set_return_data_v1` on those bytes. The actual runtime return-data observation
uses the named **RuntimeReturnData** boundary contract: this external's
side effect is not itself represented as a Lean return-data state. Fixing
state must also fix the sysvar/clock values; fixing account byte images alone
is insufficient to describe the deployed entry's runtime state.

**Compute units are outside the Lean emission.** No theorem here claims a
CU value, CU bound, or CU determinism from the emitted `Result`. A deterministic
runtime CU observation would additionally require a pinned execution/cost
semantics and complete runtime state. It is therefore not part of the
formal emitted-model observable claim. The trust-row source is
`ASPIS-TRUST-ROWS-20261112.md`, RuntimeReturnData boundary decision B (form 5),
and the verifier trust map's RuntimeReturnData/RuntimeClockSlotBinding rows.
No new external contract is assumed or discharged in this round.

### Why existing value/membership results cannot close S3

`no_value_cost_bound` proves an explicit general obstruction: for every N,
there is a finite DigCode returning the same Result as one stateless digest
call for **every** digest instance, yet making N+1 requests under `dig H`.
`repeat_value` includes error/div results, and `repeat_count` counts the
repeated requests. Consequently a universally correct value reification,
or its membership consequence, cannot supply a multiplicity bound. This
is not a counterexample to the proposed emitted bound of 1,390; it is a
counterexample to inferring that bound from the existing value interface.

The source transcript `queries_budget` instead uses `queries_eq_chain`, an
equality of **call syntax**. The new `Within` predicate recursively counts
each `.call` once and retains all reply branches. It contains no emitted
verifier conclusion. Its terminal cases include `.fail` and `.div`, so
`within_bind` correctly permits early termination without running a suffix.
`source_sampler_counts` has no sampler-success or row-range precondition.

### Full theorem statements, locations and classification

All following declarations are in `AspisRefine.CallCount`. Types and
abbreviations resolve under the imports and open namespaces of the linked
source file. These are the full statements as written, without their proofs.
The concrete model and local source-helper results have no proposition
hypotheses. The reusable algebra lemmas take only the explicit syntactic
budget inequalities/predicates shown below: `within_trace` takes `hp`;
`within_mono` takes `h,hp`; `within_bind` takes `hp,hf`. These are generic
compositional lemmas, not assumed budgets of the verifier or any concrete
stage. No structure, axiom, or source-cost contract supplies the missing
S3 conclusion.

`count_bind` — `lean/refine/AspisDigCallCount.lean:18`.

Generic model algebra: add costs in evaluation order.

```lean
theorem count_bind {A B : Type} (H : Oracle) (p : Program Bytes State A)
    (f : A → Program Bytes State B) :
    count H (bind p f) = count H p + count H (f (eval H p).2)
```

`terminal_counts` — `lean/refine/AspisDigCallCount.lean:24`.

Generic digest syntax: terminal success, failure and abort spend zero further calls.

```lean
theorem terminal_counts {A : Type} (H : Oracle) (a : A) (e : Error) :
    (DigCode.trace H (.done a)).length = 0 ∧
    (DigCode.trace H (.fail e : DigCode A)).length = 0 ∧
    (DigCode.trace H (.div : DigCode A)).length = 0
```

`within_trace` — `lean/refine/AspisDigCallCount.lean:38`.

Generic digest syntax: discharge an explicit recursive budget into an all-oracle trace bound.

```lean
theorem within_trace {A : Type} (n : Nat) (p : DigCode A) (hp : Within n p)
    (H : Oracle) : (DigCode.trace H p).length ≤ n
```

`repeat_value` — `lean/refine/AspisDigCallCount.lean:56`.

Generic digest syntax: repeated stateless calls have the same Result for every instance.

```lean
theorem repeat_value (ps : Parts) (n : Nat) (D : aspis_core.digest.Digest32 Unit) :
    DigCode.run D (repeatCall ps (n+1)) = DigCode.run D (DigCode.once ps)
```

`repeat_count` — `lean/refine/AspisDigCallCount.lean:65`.

Generic digest syntax: repetitions are still separately charged.

```lean
theorem repeat_count (ps : Parts) (n : Nat) (H : Oracle) :
    (DigCode.trace H (repeatCall ps n)).length = n
```

`no_value_cost_bound` — `lean/refine/AspisDigCallCount.lean:73`.

Generic interface obstruction; not a counterexample to the source upper bound.

```lean
theorem no_value_cost_bound (ps : Parts) (N : Nat) (H : Oracle) :
    ∃ p : DigCode Unit,
      (∀ D, DigCode.run D p = DigCode.run D (DigCode.once ps)) ∧
      N < (DigCode.trace H p).length
```

`pairs_count` — `lean/refine/AspisDigCallCount.lean:86`.

Model schedule: exact two calls per squeeze/advance pair.

```lean
theorem pairs_count (H : Oracle) (out : List State → List State → Operations.C)
    (k : Nat) (s : State) (bs xs : List State) :
    count H (Operations.pairs out k s bs xs) = 2*k
```

`row_count` — `lean/refine/AspisDigCallCount.lean:97`.

Model schedule: row-dependent upper bound on every message constructor.

```lean
theorem row_count (H : Oracle) (i : Nat) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) : count H (Operations.row i P m) ≤ rowBudget i
```

`rows_count` — `lean/refine/AspisDigCallCount.lean:120`.

Model schedule: compose row budgets over any range.

```lean
theorem rows_count (H : Oracle) (pr : AspisR33.ProtocolR33) (stored : Bytes)
    (pf : LiteralByteProtocol.Proof) (k i : Nat) (P : LiteralTranscript.Prefix) :
    count H (Operations.run pr stored pf k i P) ≤ rowsBudget k i
```

`rowsBudget40` — `lean/refine/AspisDigCallCount.lean:129`.

Small arithmetic fact: the explicit forty row budgets sum to 136.

```lean
theorem rowsBudget40 : rowsBudget 40 0 = 136
```

`schedule40_count` — `lean/refine/AspisDigCallCount.lean:131`.

Model schedule: all-oracle, all-message upper bound of 136; no verify_hooked join.

```lean
theorem schedule40_count (H : Oracle) (pr : AspisR33.ProtocolR33) (stored : Bytes)
    (pf : LiteralByteProtocol.Proof) (P : LiteralTranscript.Prefix) :
    count H (Operations.run pr stored pf 40 0 P) ≤ 136
```

`merkle_level_count` — `lean/refine/AspisDigMerkleCount.lean:19`.

Merkle model: bound calls and the next frontier simultaneously, including rejection.

```lean
theorem merkle_level_count (H : Oracle) (fuel : Nat) (live : Live) (nodes : Bytes) :
    count H (runLevel fuel live nodes) ≤ fuel ∧
    frontierSize (eval H (runLevel fuel live nodes)).2 ≤ fuel
```

`merkle_levels_count` — `lean/refine/AspisDigMerkleCount.lean:64`.

Merkle model: bound every level using the shrinking frontier; no node-availability premise.

```lean
theorem merkle_levels_count (H : Oracle) (height : Nat) (live : Live) (nodes : Bytes) :
    count H (runLevels height live nodes) ≤ height * live.length
```

`MerkleFact_nodeCount` — `lean/refine/AspisDigMerkleCount.lean:90`.

Merkle model: all three merged trees cost at most 1,254 on arbitrary Parsed values.

```lean
theorem MerkleFact_nodeCount (H : Oracle) (p : OraclePortCompactDraft.Parsed)
    (q : Fin 22 → Fin 262144) :
    count H (AspisOneTx.verifyMergedAll p q) ≤ 1254
```

`schedule_merkle_count` — `lean/refine/AspisDigMerkleCount.lean:147`.

Composed model theorem: transcript and dependent merged trees cost at most 1,390.

```lean
theorem schedule_merkle_count {Input : Type} (input : Input) (H : Oracle)
    (pr : AspisR33.ProtocolR33) (stored : Bytes) (pf : LiteralByteProtocol.Proof)
    (P : LiteralTranscript.Prefix) (p : OraclePortCompactDraft.Parsed)
    (queries : LiteralTranscript.Prefix → Fin 22 → Fin 262144) :
    count H (bind (Operations.run pr stored pf 40 0 P)
      (fun Q => AspisOneTx.verifyMergedAll p (queries Q))) ≤ submissionCharge input
```

`campaign_charge` — `lean/refine/AspisDigMerkleCount.lean:159`.

Input-only charge arithmetic; does not prove an emitted campaign bound.

```lean
theorem campaign_charge {Input : Type} (inputs : List Input) :
    (inputs.map submissionCharge).sum = 1390 * inputs.length
```

`within_mono` — `lean/refine/AspisDigSourceCount.lean:13`.

Generic digest syntax: weaken a budget.

```lean
theorem within_mono {A : Type} (p : DigCode A) (n m : Nat)
    (h : n ≤ m) (hp : Within n p) : Within m p
```

`within_bind` — `lean/refine/AspisDigSourceCount.lean:27`.

Generic digest syntax: compose budgets with failure/abort short-circuiting.

```lean
theorem within_bind {A B : Type} (p : DigCode A) (f : A → DigCode B)
    (n m : Nat) (hp : Within n p) (hf : ∀ a, Within m (f a)) :
    Within (n+m) (p.bind f)
```

`within_ofResult` — `lean/refine/AspisDigSourceCount.lean:42`.

Generic source-helper syntax: a digest-free Result continuation costs zero.

```lean
theorem within_ofResult {A : Type} (r : Result A) : Within 0 (DigCode.ofResult r)
```

`byte_method_budgets` — `lean/refine/AspisDigSourceCount.lean:50`.

Local source-helper syntax: absorb/block/resume/start budgets 1/3/0/1.

```lean
theorem byte_method_budgets (self : Transcript.T) (row : U8) (payload : Slice U8)
    (state : DigestBytes) (variant : Transcript.Variant) :
    Within 1 (Transcript.absorb self row payload) ∧
    Within 3 (Transcript.block self row payload) ∧
    Within 0 (Transcript.resume state) ∧
    Within 1 (Transcript.start state variant)
```

`scalar_budgets` — `lean/refine/AspisDigSourceCount.lean:61`.

Local source-helper syntax: scalar_k and scalar cost at most three, including sampler failure.

```lean
theorem scalar_budgets (self : Transcript.T) (row : U8) (payload : Slice U8)
    (nonzero : Bool) :
    Within 3 (Transcript.scalar_k self row payload) ∧
    Within 3 (Transcript.scalar self row payload nonzero)
```

`queries_budget` — `lean/refine/AspisDigSourceCount.lean:73`.

Local source-helper syntax: the emitted queries reification costs at most seventeen.

```lean
theorem queries_budget (self : Transcript.T) (row : U8) (payload : Slice U8) :
    Within 17 (Transcript.queries self row payload)
```

`semantic_budget` — `lean/refine/AspisDigSourceCount.lean:81`.

Local source-helper syntax: row-order failure or three digest calls.

```lean
theorem semantic_budget (self : SemanticTranscript.T) (row : U8) (framed : Slice U8) :
    Within 3 (SemanticTranscript.sample_block_validated self row framed)
```

`source_sampler_counts` — `lean/refine/AspisDigSourceCount.lean:89`.

Local source-helper trace bounds, not a verifier control-flow theorem.

```lean
theorem source_sampler_counts (H : Oracle) (self : Transcript.T) (row : U8)
    (payload : Slice U8) (nonzero : Bool) :
    (DigCode.trace H (Transcript.scalar_k self row payload)).length ≤ 3 ∧
    (DigCode.trace H (Transcript.scalar self row payload nonzero)).length ≤ 3 ∧
    (DigCode.trace H (Transcript.queries self row payload)).length ≤ 17
```

### Validation and evidence

The round started by reading `/Users/dominic/ZK/AGENTS.md` in full and running
`bash W/p0/env/check_env.sh`. All four pinned emission source hashes matched.
The verifier Funs used for source inspection has the expected SHA-256
7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3.
No Rust, emitted Lean, Aeneas library, or model source was edited.

Each compile checked HOLD immediately before launch; it was absent. Each
fresh attempt ran sequentially through the required wrapper:

```text
FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 180 env LEAN_PATH=W/p0/dig/objs:$(cat W/p0/lead/lean_path_verifier.txt) /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -o W/p0/dig/objs/MODULE.olean.new W/p0/dig/src/MODULE.lean
```

The smallest new module CallCount passed before dependent MerkleCount and
SourceCount. Successful objects were installed under the lane overlay only.
Source replacements were written to `.new` and renamed, retaining old
sources in the lane quarantine. Read-only cached model, emission, sampler,
and supplier dependencies were reused. No object tree was copied, no
package-wide build, full-manifest replay, runtime suite, or Rust gate ran.
No memory-pressure failure occurred and no cap was raised.

`P0-DIG-R12-COMPILES.json` contains exact argv, LEAN_PATH, source SHA-256,
exit, wall time, peak RSS, swaps, cgroup admission/limits/events and all
axioms diagnostics for **every** compile attempt. Source identity is base
revision `ea5cd1626ff9433f61f7830ba16067da9c5c6f95` plus the per-attempt source
hash. This is focused cached-object validation, not a formal release replay.

| Attempt | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | --- | --- | --- |
| DIG12-count-1 | 1 | 0:01.84 | 4393896 | 0 |
| DIG12-count-2 | 0 | 0:01.82 | 4405804 | 0 |
| DIG12-merkle-1 | 1 | 0:02.07 | 4397220 | 0 |
| DIG12-merkle-2 | 1 | 0:01.95 | 4395864 | 0 |
| DIG12-merkle-3 | 0 | 0:02.07 | 4408456 | 0 |
| DIG12-source-1 | 1 | 0:02.00 | 4394160 | 0 |
| DIG12-source-2 | 1 | 0:01.80 | 4393272 | 0 |
| DIG12-source-3 | 1 | 0:01.83 | 4393684 | 0 |
| DIG12-source-4 | 0 | 0:01.91 | 4401420 | 0 |

CallCount attempt 1 exposed an unsplit conditional in the invalid-message
cost case; attempt 2 split the small row-budget condition and passed.
MerkleCount attempt 1 exposed missing definition simplification, Boolean
conditional reduction, and an unspecified transcript prefix; attempt 2
resolved those and exposed a multiplication-normalization mismatch;
attempt 3 normalized that inequality and passed. SourceCount attempts 1–3
resolved recursive-predicate unfolding, successor-addition normalization,
and a terminal match tactic; attempt 4 passed. These were proof elaboration
failures, not source counterexamples or resource failures. Failed-attempt
axioms diagnostics are retained for provenance and are not accepted audits.

Accepted final audits: CallCount-2 (11 declarations), MerkleCount-3 (5),
SourceCount-4 (8). CallCount and MerkleCount use only propext,
Classical.choice, Quot.sound or subsets. SourceCount's `queries_budget` and
`source_sampler_counts` additionally list the pinned external
`core.array.Array.map`: trust map `core::array::{[T; N]}::map`, row
**CoreArraySliceOps (HM-D)**. This comes through the reused
`queries_eq_chain` and its opaque sampler continuation; the count proof
uses no behavioural equation for Array.map and needs no new contract.
All other SourceCount audits contain only the three logical axioms or
subsets. No new non-emission axiom or forbidden reduction mechanism occurs.

| Final module | SHA-256 |
| --- | --- |
| AspisDigCallCount | fb535d7813817e6225439de3d9c883344d0d365ecae5d153d76a9ea2953627c2 |
| AspisDigMerkleCount | ad71a71b05b2b1bc95742f783a2107d3cd1c8efb8030e10cf0b7ba68b1c262b4 |
| AspisDigSourceCount | 5922c578fd2e7e760a6a8c101dde245cdbb43ff05c78773caf42ca6c51f6df09 |

### Remaining blocker and next deliverable

No all-input emitted digest-cost semantics is connected to `verify_hooked`.
The existing transcript reifications cover local calls, while the schedule
and supplier results do not prove that all calls reached on rejected paths
are dominated by the schedule. The mutable Merkle loop's stored-sibling
count does not supply a digest-call cost join. Wrapping integer progress
in those emitted loops must be established from the checked bounds when
building that join; this round's Nat-model proof does not discharge it.

Next deliverable: a cost-preserving structural instrumentation of the
emitted digest-bearing bind/loop control flow (including `prepare_packed`,
`final_sumcheck_checks`, `merged_tree`, and `verify_counting_merged`), with
failure/abort prefixes retained; prove the local budgets against that
instrumentation and compose at `verify_hooked`. The runtime entry/caller
join must then show arbitrary entry-domain inputs either reject before the
hooked call or invoke it within the same bound. Do not use universal Result
equality or query membership as a replacement for that source cost proof.
There is no counterexample here to the actual S3 obligation, and it has not
been weakened to successful or accepted executions.

No host-only finding was needed. Status: target not yet established.


## Round 13 — oracle-dependent context and the SemEndpoint guard

Merged `origin/future-version` first, in one git operation. Round-12 head
`da24333e901`; post-merge source base `79716ba3461ca00ff1d1c71284ab2d120e84dfae`.
The merge message was amended after validation to add the required suffix;
its source tree is unchanged. Final merge commit:
`2d36d40da2f5f8d7f13e31c0385b89ddab8bcd09`; receipts retain the original
compile-time base revision above.
Read both addenda in `W/p0/dig/LEAD-NOTES.md` and all of
`/Users/dominic/ZK/AGENTS.md`. The environment check passed all four pinned
emission hashes. No Rust, emitted Lean, Aeneas or model source was changed.
The emitted all-input call-count join remains parked; no further work on it
was done. Campaign accounting remains with the owner. Round 12's next-cost
work paragraph is historical and is not this round's next deliverable.

### Oracle-dependent context

`AspisRefine.Transport.transport_ctx`, `lean/refine/AspisDigTransport.lean:125`,
is a model transport theorem, not discharge of the Rust refinement premise.
Its full statement is:

```lean
theorem transport_ctx {Context : Type}
    (RustAccepts : Context → (Bytes → State) → Input → Prop)
    (D : LiteralByteProtocol.Decoder) (P : Prover)
    (refines : ∀ context H input, RustAccepts context H input → ModelAccepts D H input)
    (ctx : (Bytes → State) → Context) (g : Bytes → State) :
    mean (fun H : {q // q ∈ domain (lengthLimit P)} → State =>
      rustFailureMass RustAccepts (ctx (extendWith (domain (lengthLimit P)) H g)) D P
        (extendWith (domain (lengthLimit P)) H g)) ≤
      lazyMean (AspisR33.exp D P) (fun _ => none)
        RawRecordedOracleExtractionMassBin.failureMass
```

The only Prop hypothesis is the brief's unchanged all-context/all-oracle/
all-input pointwise acceptance refinement. `ctx` and `g` are arbitrary
functions; no independence, distribution, or constant-context premise is
introduced. The proof applies the same indicator inclusion at `(ctx H,H)`
and the unchanged finite-support extension law. It preserves the experiment,
private-coin failure event and right-hand side. It does not establish the
pointwise emitted acceptance implication or decide campaign accounting.

### Guard check: construction succeeds; the public Fields conjunct obstructs the endpoint

Audit the definitions, rather than the word “Fields”. In the recorded host
source `x6/ported-src/AspisLib_Guard.lean:41` (the OraclePortAdmission module),
`Guard p` is exactly tag 2, Schedule, and existence of a Fields witness.
`D0InstanceAdmission.lean:17` defines Fields as:

```lean
SemanticPublicWire.parsePublic p.statement.pubBytes = some i.decoded ∧
p.rounds[31]? = some (LiteralTranscript.erase i.m31,
  (TranscriptView.Value.queries (.ok i.queryBytes), i.state31)) ∧
p.rounds[32]? = some (LiteralTranscript.erase i.m32,
  (TranscriptView.Value.ordinary i.rho, i.state32)) ∧
LiteralTranscript.valid 31 i.m31 ∧ LiteralTranscript.valid 32 i.m32
```

There is no relation, fold, opening, Merkle, query-decoding, or matching-data
condition in Fields. In particular it places **no constraint on i.data**;
`OraclePortDataChoiceDraft.erased_fields_ignore_data` already records this.
`Prepared.new`, pinned Funs.lean:12373–12504, branches on the emitted query
result before returning Ok, and samples rho next. On the parser's two-fold
path those rows are 31 and 32. Those two checks are early, not later fold or
Merkle checks. Their equality to the corresponding model causal states
still requires the emitted semantic-prefix/Prepared sampler composition;
this round does not claim that missing composition has been proved.

The important additional finding is Fields' **first** conjunct. The model
parser consumes all of statement.pubBytes and accepts at most 1455 bytes
(`SemanticPublicCodecComplete.parsed_length_bound`). `Messages.transcript`
preserves those public bytes exactly. P2-SEM's already committed
`AspisSemanticPublicSerialization.public_transfer_bytes` and
`public_withdrawal_bytes` give the actual serialized lists on their explicit
canonical field/transition domains; `AspisSemanticPublicEquation` gives
lengths **1520 / 1524** (lines 135 / 140). `Semantic.absPublic` preserves all
of these bytes. Thus the strict Fields public parse cannot hold for these
public frames, independently of H, proof contents, successful samplers, or
any later fold/Merkle checks. This reuses the existing public-binding suffix
finding (`P2-SEM-ROUND1.md:100–137`); it does not remove the suffix or change
the model. The tag 2 itself is fixed by `publicOfBytes`.

Consequently the requested positive Guard theorem is not established: the
obstruction is **not** a Fields check deferred until folds/Merkle. Splitting
early/late relation endpoints alone cannot solve this public-codec mismatch.
`PublicEndpoint` also asks for the same strict model public parse, so that
conditional endpoint must not be treated as discharged on the pinned public
serialization. Lead/P2-SEM must reconcile this already recorded codec join.
This is recorded as an exact public-codec domain difference, not a reason
to abandon the other obligations or silently restrict the emitted caller to
shorter public frames. On the oversized model-frame subdomain, the strict
public parse and hence Fields/Guard reject. No complete emitted
successful-execution counterexample or accepted runtime fixture is claimed here; the new negative theorems are unconditional model
facts on the oversized-public subdomain, and the serializer connection uses
the prior P2-SEM theorem statements with their canonicality restrictions.

### New guard-audit theorems

All declarations are in `lean/refine/AspisDigGuard.lean`, namespace
`AspisRefine.Messages`. These are model/construction facts, not complete
source-to-model refinements. Full statements:

```lean
theorem msgsOf_schedule_shape (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (i : Nat) (hi : i < 33) :
    UnifiedSampler.messageValid i (LiteralTranscript.erase (msgsOf D E pub b parsed H i))

theorem transcript_schedule (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) (H : Bytes → State) :
    D0ScheduleAdmission.Schedule (AspisOneTx.take33 (transcript D E pub b parsed H 40))

theorem transcript_not_fields_of_public_oversized (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hl : 1455 < pub.pubBytes.length) :
    ¬ ∃ i, D0InstanceAdmission.Fields
      (AspisOneTx.take33 (transcript D E pub b parsed H 40)) i

theorem transcript_not_guard_of_public_oversized (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hl : 1455 < pub.pubBytes.length) :
    ¬ OraclePortAdmission.Guard
      (AspisOneTx.take33 (transcript D E pub b parsed H 40))
```

Locations: lines 16, 30, 48, 65 respectively. The shape lemma's `i < 33`
selects the brief's first-33 prefix. Schedule has no Prop hypotheses at all.
The negative lemmas' size hypothesis names the rejected model subdomain;
it does not assume any acceptance or desired refinement conclusion. No
trust contract or word-width hypothesis is introduced. No fields from later
Rust checks are taken as premises. All byte and parser inputs are arbitrary,
including rejected/short proof inputs. These results do not assert Fields
on the remaining public-size domain or establish sampler/source-state joins.

`oversized_public_domain_nonempty`, `AspisDigGuard.lean:76`, additionally
proves (without hypotheses):

```lean
∃ pub : LiteralTranscript.Public, pub.tag = 2 ∧ pub.pubBytes.length = 1520
```

It establishes nonemptiness of the rejected size regime within the actual
model frame carrier, without evaluating concrete oracle outputs or codec
byte lists. It is not a claim that a full emitted verifier succeeds on that
particular public value.

### Validation

`P0-DIG-R13-COMPILES.json` records every fresh attempt: exact target/argv,
LEAN_PATH, source SHA-256, base revision, exit, wall time, peak RSS, swaps,
cgroup limits/peak/events, admission log and full axioms output. Commands were
sequential, with HOLD absent at each launch:

```text
FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 180 env LEAN_PATH=W/p0/dig/objs:$(cat W/p0/lead/lean_path_verifier.txt) /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -o W/p0/dig/objs/MODULE.olean.new W/p0/dig/src/MODULE.lean
```

| Attempt / target | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | --- | --- | --- |
| DIG13-transport-1 / AspisDigTransport | 1 | 0:08.98 | 4393860 | 0 |
| DIG13-transport-2 / AspisDigTransport | 0 | 0:04.55 | 4401252 | 0 |
| DIG13-guard-1 / AspisDigGuard | 1 | 0:08.11 | 4393008 | 0 |
| DIG13-guard-2 / AspisDigGuard | 1 | 0:06.52 | 4388832 | 0 |
| DIG13-guard-3 / AspisDigGuard | 0 | 0:06.75 | 4402796 | 0 |

Transport attempt 1 tried specializing `transport` at function-valued Context;
its definitional unification hit maxRecDepth. Attempt 2 used the direct
pointwise indicator proof instead and passed. Guard attempt 1 found an
unavailable List lemma name and maxRecDepth while simplifying the concrete
1520-byte witness length. Attempt 2 used `getElem?_eq_some_iff` and a symbolic
`List.length_replicate` rewrite; it exposed an ambiguous Byte annotation.
Attempt 3 qualified the byte type and passed. No recursion limit or memory
cap was raised. The final witness proof rewrites length symbolically and
does not normalize a concrete byte list or recurrence.
Failed-attempt `sorryAx` diagnostics are retained only as failure evidence;
they are not accepted theorem audits. Final successful sources contain no
sorry/admit, new axiom, native_decide or ofReduceBool.

Accepted audits: all seven declarations printed by Transport attempt 2 use
only `propext, Classical.choice, Quot.sound`. All five Guard attempt-3
statements use only that set or a subset; `oversized_public_domain_nonempty`
uses only `propext`. There are **no emitted external axioms** in these final
audit outputs and no new behavioural contract hypotheses.

| Final module | SHA-256 |
| --- | --- |
| AspisDigTransport | c3cf3ab4397e39a071b3c0ae092e3dce6127765ee4ab8a3a4fc5c3c1e96378d3 |
| AspisDigGuard | eb2440fa860c7168afb3fa04fc69a33737f1bf2bfcd0614d1e8c42622a937369 |

Transport attempt 2 waited in the wrapper's load admission loop before Lean
started (exact times in the receipt); at the ten-minute review the job was
still waiting, with no Lean reduction running. No admission rule was
bypassed. All scopes used 8 GiB / 6 GiB high / swap max 0; no memory-pressure
failure occurred. The lane footprint is 25 MiB. Old source/object versions
were retained under `W/p0/dig/quarantine`; replacements were written to new
files and renamed. Successful objects were installed only in the lane overlay.

Read-only cached emission/model/Aeneas/Mathlib and prior DIG dependency objects
were reused by reference. P2-SEM public serializer/length proofs were inspected
and reused as recorded source evidence; they were **not** imported through a
new lane overlay or recompiled here. The new guard audit depends on the
existing model public-codec length lemma directly. No package-wide replay,
full-manifest replay, runtime/adversarial suite or Rust gate ran: this is
focused cached-object validation, not a formal release replay. Final static
checks included `git diff --check` and a forbidden-mechanism source search.

### Remaining blocker and next deliverable

P2-SEM/lead must reconcile the pinned serializer's full public bytes with the
strict model parser used by both PublicEndpoint and Fields. Moving relation,
fold or Merkle conditions out of SemEndpoint will not discharge this exact
public-parse conjunct. The separate early semantic-prefix/Prepared-to-model
sampler join remains open; source query success cannot simply be identified
with model row-31 success by equality of final outputs or query membership.
Use the unconditional `transcript_schedule` now, and retain the exact negative
Guard theorem when checking the public codec domain. No caller restriction,
model rewrite, positive Guard theorem, full emitted success counterexample,
or complete source-to-model acceptance refinement is claimed.

The emitted all-input count join remains parked, and the owner retains the
campaign-accounting decision. Status: target not yet established.

## Lead review of rounds 12-13 (zk-11, 16 November 2026)

Accepted.
- Round 12: the model composition's digest calls are bounded at 1,390 (136 transcript + 1,254 Merkle), with an input-only campaign charge. The emitted all-input call-count join is PARKED: value or membership equality cannot fix call multiplicities, so it needs a syntactic count over the emitted call structure, or measurement. The campaign-accounting decision is still with the owner.
- Round 13: transport_ctx, with an oracle-dependent context and the unchanged premise. Schedule is proved unconditionally for the msgsOf transcript. The Guard finding is confirmed: Fields needs a public parse that accepts the deployed 1520/1524-byte frames. This is the pre-binding parser that lane R-BIND is correcting, OraclePortAdmission is in R-BIND's affected set, and Fields becomes provable once the corrected carrier lands. Later checks cannot repair it, so this is not an endpoint split.
Status: target not yet established.


## Round 14 — transcript-reader composition (partial)

Merged `origin/future-version` first: already up to date, source base
`f90fe76d4f1d29351f3010f01346bfd0a80c274a`. Read
`/Users/dominic/ZK/AGENTS.md` completely and the host lane lead notes.
`p0/env/check_env.sh` passed all four pinned emission hashes. No Rust,
emission, Aeneas, or model source was edited. The emitted all-input count
join remains parked.

### Exact result and remaining requested theorem

The requested `DigFact_readers` is **not established** by this round's
source-tail results. In particular, do not substitute
`prepared_new_native_readers` for the reader clauses of
`AspisJoinInterface.SemEndpoint`. It proves legality of the native query
list and canonicality of native rho, but does not identify either with the
causal `Messages.transcript` or construct `input parsed q (take33 tr)`.
No theorem named `DigFact_readers` is supplied with a weaker statement or
with these missing facts hidden in premises.

The new source-helper module is `lean/refine/AspisDigPreparedReaders.lean`,
namespace `AspisRefine.Messages`. `prepared_end_readers` composes the
actual emitted query/rho tail on the two-fold row-31 path: its ordered
query list and stopping continuation state are the existing Q22 program's;
rho is sampled at row 32 from precisely that continuation, without a
reseed. `prepared_new_sampler_fields` extracts the actual returned native
fields from successful Prepared.new without assuming successful arithmetic
at unrelated model data. `prepared_new_native_readers` derives both native
query legality and native rho canonicality on the entire successful
Prepared.new domain, including its one-fold branch. These are local
source-to-model sampler/helper refinements, not full transcript refinement,
Guard, acceptance, or a composed security theorem.

### R-BIND dependency and reader audit

The lead ruling supersedes the round-13 public finding as an outstanding
R-BIND repair, not a reason to work around Fields. Fields will be re-proved
over the corrected carrier after R-BIND lands. No parser, carrier, Guard,
or public statement was changed here. No public parse was inferred from
`absPublic` alone.

The requested final theorem must take the corrected public statement as
an explicit R-BIND input, alongside `absPublic pub = .ok (some mpub)`,
`parseSummed = some parsed`, the exact buffered parser cut and its abstract
parse equality, and the named successful verify_unobserved/Prepared.new
producers. It must return a single shared pair q/i with the SemEndpoint
reader equations and rho identity. Two proof steps remain in this lane:

1. Identify the native Prepared query-input state with the causal state
after model row 30, composing the semantic public initialization, begin,
semantic_rounds, circle rows 25/26, the reseed and Prepared rows 27–30.
The present source-tail theorem deliberately starts at an arbitrary State
and assumes no such equality.
2. Establish successful `LiteralMatchingData.read` on the parser-derived
`typedRows`, then construct the model `input` witness using the corrected
public parse and causal rows 31/32. `input` is not merely a projection of
Fields: OraclePortStoredDecisionDraftC4.lean:44 also executes
`LiteralMatchingData.read`. That reader executes LiteralOpeningView.read,
readSecond, the strict final payload decoder, vAt, and the four ordinary
challenge readers. Parser success and the causal sampler schedule must
supply those subreads; they are not added as endpoint hypotheses here.

### Full new statements and hypotheses

All data arguments are arbitrary native/model values. Source success
premises are exact emitted computations or the source decomposition
`preparedSamples`/`preparedSampleEnd`, proved equivalent to the relevant
part of Prepared.new by the existing `prepared_new_split`. Helpers with a
row bound state the transcript byte-frame domain; actual caller rows are
30/31 and satisfy it. No whole-verifier success is inferred from subcall
success. `digest_state_exists` has no Prop premise. The only behavioural
contract is the existing named `CoreArraySliceOps.arrayMap` contract,
needed for the pinned opaque external's ordered FnMut semantics.
No public parse, CanonSem, canonical claim, arithmetic/model matching,
reader success, causal state equality, or conclusion-bearing structure is
assumed by the new theorems.

`AspisDigPreparedReaders.lean:22`:

```lean
theorem prepared_end_readers
    (Contract_arrayMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (s : State) (v : verifier.View)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (out : Relation.PreparedSamples)
    (h : Relation.preparedSampleEnd (dig H) v ⟨bytesOf s,()⟩ 31#u8
      gamma kappa alpha0 alpha1 = .ok (.Ok out)) :
    let a := H (RawTranscriptFrameBytes.absorb s 31 (FinalRows.framed v.final_message))
    let qr := (Q22SamplerProgram.challengeRun H a).2
    let b := (step H (H (RawTranscriptFrameBytes.absorb qr.2 32 (FinalRows.framed
      (Array.to_slice (Aeneas.Std.Array.empty U8)))))).1
    ∃ q : Fin 22 → Fin 262144,
      qr.1 = .ok (out.queries.val.map UScalar.val) ∧
      LiteralQueryRead.decode (out.queries.val.map UScalar.val) = some q ∧
      CanonQM31 out.rho ∧ absQM31 out.rho = SelectedChallengeMap.rhoOf (R0P.SemSource.semChal b) ∧
      out.gamma = gamma ∧ out.kappa = kappa ∧ out.alpha0 = alpha0 ∧ out.alpha1 = alpha1
```

`AspisDigPreparedReaders.lean:80`:

```lean
theorem digest_state_exists (a : DigestBytes) : ∃ s : State, bytesOf s = a
```

`AspisDigPreparedReaders.lean:94`:

```lean
theorem queries_success_decode
    (Contract_arrayMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (t t' : transcript.Transcript Unit) (row : U8) (hr : row.val < 96)
    (payload : Slice U8) (qs : Array U32 22#usize)
    (h : transcript.Transcript.queries (dig H) t row payload = .ok (.Ok qs,t')) :
    ∃ q : Fin 22 → Fin 262144, LiteralQueryRead.decode (qs.val.map UScalar.val) = some q
```

`AspisDigPreparedReaders.lean:127`:

```lean
theorem prepared_end_decode
    (Contract_arrayMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (v : verifier.View) (t : transcript.Transcript Unit)
    (row : U8) (hr : row.val < 96)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (out : Relation.PreparedSamples)
    (h : Relation.preparedSampleEnd (dig H) v t row gamma kappa alpha0 alpha1 = .ok (.Ok out)) :
    ∃ q : Fin 22 → Fin 262144, LiteralQueryRead.decode (out.queries.val.map UScalar.val) = some q
```

`AspisDigPreparedReaders.lean:147`:

```lean
theorem prepared_samples_decode
    (Contract_arrayMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (sem : r1_semantic.Verified Unit) (v : verifier.View)
    (out : Relation.PreparedSamples)
    (h : Relation.preparedSamples (dig H) sem v () = .ok (.Ok out)) :
    ∃ q : Fin 22 → Fin 262144, LiteralQueryRead.decode (out.queries.val.map UScalar.val) = some q
```

`AspisDigPreparedReaders.lean:167`:

```lean
theorem prepared_new_sampler_fields (H : Oracle) (sem : r1_semantic.Verified Unit)
    (v : verifier.View) (scratch g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (p : verifier.Prepared)
    (h : verifier.Prepared.new (dig H) sem v () scratch = .ok (.Ok p,g)) :
    ∃ out : Relation.PreparedSamples,
      Relation.preparedSamples (dig H) sem v () = .ok (.Ok out) ∧
      p.rho = out.rho ∧ p.queries = out.queries ∧ p.state = out.state
```

`AspisDigPreparedReaders.lean:191`:

```lean
theorem prepared_new_rho_canonical (H : Oracle) (sem : r1_semantic.Verified Unit)
    (v : verifier.View) (scratch g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (p : verifier.Prepared)
    (h : verifier.Prepared.new (dig H) sem v () scratch = .ok (.Ok p,g)) :
    CanonQM31 p.rho
```

`AspisDigPreparedReaders.lean:202`:

```lean
theorem prepared_new_native_readers
    (Contract_arrayMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (H : Oracle) (sem : r1_semantic.Verified Unit)
    (v : verifier.View) (scratch g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (p : verifier.Prepared)
    (h : verifier.Prepared.new (dig H) sem v () scratch = .ok (.Ok p,g)) :
    CanonQM31 p.rho ∧ ∃ q : Fin 22 → Fin 262144,
      LiteralQueryRead.decode (p.queries.val.map UScalar.val) = some q
```

### Reused dependencies and trust boundary

The direct imported source/decomposition files were compared against their
cached lane source copies; all six SHA-256 values agree with this worktree:

| Module | SHA-256 |
| --- | --- |
| AspisPreparedSamplerFacts | b4a44b341cec17c8795d8774c956279d3a892402cdcb027e32137398b8897ba7 |
| AspisPreparedValues | 1f9a2d24e7fc322b52963daed4a0173eea88b361994af9707d97940db57571ef |
| AspisDigQueriesModel | cef52a3c189513f16a4864eef44248687088ddd3c3b59a0706f73196c1d991c9 |
| AspisDigFinalRows | dff91e5c3ab7f43917c1355f3f692382110bb0d63d2102ae53ca598468c7f2bc |
| AspisSamplerCanonical | 7ca3902fc30be638ae8f912c016a611daa4840e9965a1bd44b61863660cbba52 |
| contracts/CoreArraySliceOps_arrayMap | d54a9b79c05d86481e03831c7e404cbe22f9d4faac70b1f67ef81610e2e5926e |

The only emitted external in the successful audits is
`core.array.Array.map`, pinned FunsExternal, trust-map row
`CoreArraySliceOps`. Its existing Prop contract
`AspisContracts.CoreArraySliceOps.arrayMap` is reused unchanged; it states
ordered sequential FnMut application while preserving closure state and
outer Result failures. Native field-extraction/canonicality theorems need
no behavioural hypothesis about map: they never evaluate its result, but
the symbol remains in the source computation that their statements mention.
Query legality/refinement uses the explicit named contract. No new external
contract or axiom was introduced. The prior contract justification and
DIG query-scanner evidence are reused, not newly replayed here.

Only the new module is a fresh compile target. Prior DIG, P1-ACC, P0-ABS,
and P0-CODEC objects, the verifier emission, R33 environment, ported model,
Aeneas and Mathlib are reused by reference. No dependency object tree was
copied. This is focused validation against cached objects, not a coherent
release rebuild or frozen manifest replay. No package-wide build,
runtime/adversarial suite or Rust gate ran; none of their covered sources
or artifacts was changed.

### Focused validation

`P0-DIG-R14-COMPILES.json` retains each exact target/argv, LEAN_PATH,
source hash, source revision, exit status, wall time, peak RSS, swaps,
stdout/stderr, limits, admission log, and cgroup events. All attempts were
sequential. HOLD was absent at each wrapper launch. Every compile used:

```text
FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 180 env LEAN_PATH=OVERLAY /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -o W/p0/dig/objs/AspisDigPreparedReaders.olean.new W/p0/dig/src/AspisDigPreparedReaders.lean
```

The first overlay was DIG / ACC / the verifier environment of record.
Attempt 2 added P0-ABS by reference; attempts 3–5 added P0-CODEC by
reference as well. These additions resolved missing cached dependency
imports; no dependency was rebuilt or copied. Exact expanded paths are
in each receipt's argv.

| Attempt | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | --- | --- | --- |
| DIG14-prepared-readers-1 | 1 | 0:00.37 | 203656 | 0 |
| DIG14-prepared-readers-2 | 1 | 0:00.88 | 1056912 | 0 |
| DIG14-prepared-readers-3 | 1 | 0:40.26 | 4406704 | 0 |
| DIG14-prepared-readers-4 | 0 | 0:06.02 | 4417724 | 0 |
| DIG14-prepared-readers-5 | 0 | 0:07.20 | 4423168 | 0 |

Attempts 1/2 failed before elaboration because the ACC import closure also
needed ABS and CODEC objects. Attempt 3 exposed the explicit frame/numeral
normalization and unfolded ResultValid needed at the decoder, plus a
heartbeat timeout when Lean tried reducing the symbolic Q22 result.
Attempt 4 made challengeRun locally irreducible and used explicit frame,
ResultValid and numeral rewrites, and passed the tail/field/canonicality
proofs. Attempt 5 extended the module with arbitrary-buffer representability,
strict query-decoder legality and the whole Prepared.new native-reader
handoff, and passed. No cap or heartbeat limit was raised. No memory-pressure
failure occurred. Attempt 5 waited for a slot and the wrapper's load admission;
no admission check was bypassed. No unchanged successful target was repeated.

All eight final theorem audits contain only `propext`, `Classical.choice`,
`Quot.sound`, and (except digest_state_exists) the pinned
`core.array.Array.map` external mapped above. There is no sorryAx,
ofReduceBool, new axiom, or native_decide in the accepted result. Attempt-3
failed diagnostics are retained only as failure evidence, not as accepted
audits. The successful object is installed only in the DIG overlay. All
replaced source versions were moved to the lane quarantine. Footprint:
25 MiB. Final static checks: `git diff --check` and a forbidden-proof-mechanism
search on the new Lean source passed.

Final source SHA-256: `2ffa02118639e77053446e77a2af5ad4da1a77cd5d5fb8afd7ec267fad669cde`.

### Handoff

Established: source query/rho-tail composition, native query legality,
returned sampler-field extraction and canonical rho on successful
Prepared.new, at the precise statements above. Retained assumptions: exact
source success and, where query semantics is evaluated, the existing
CoreArraySliceOps.arrayMap trust contract. No public hypothesis or new
model-data restriction was introduced into these local helper results.
Validation: one focused new module, five recorded attempts, final eight
axioms audits; prior dependencies reused by reference. Remaining local
proof gaps: causal-prefix/native-state identification and strict
matching-data reader construction. R-BIND still owns the corrected public
carrier/parse; no workaround was made. Next deliverable: compose those
steps into the requested single `DigFact_readers`, with the explicit
corrected public-parse input, on the exact SemEndpoint source-success
antecedents. This round does not supply that theorem.
Status: target not yet established.


## Round 15 — corrected environment and causal-state normalization

Merged origin/future-version (including R-BIND d8556ab09fa) before compiling.
The merge content was initially identified by 7c40a3f0076; its commit message
was then corrected to the required suffix, yielding a2f307d9dfa with identical
source content. Receipt source revisions retain the initial content-identical
merge identifier. The pinned verifier and Pool Funs/Types hashes all passed
`bash W/p0/env/check_env.sh`. Pool objects were not put on LEAN_PATH.

Every receipt records the expanded path: DIG overlay, corrected BIND overlay,
ACC/ABS/CODEC/PARSE/SEM overlays by reference, then the verifier-bind environment
(with ENV, X6, pinned verifier emission, Aeneas and Mathlib). BIND precedes ENV
and X6. Thirty-one DIG dependency modules were recompiled individually in
dependency order because the environment changed; all passed. This was a
focused closure for PreparedReaders/MsgsAlignment/MsgsSuppliers/PublicInit,
not a frozen manifest replay. Other lane objects remain reused by reference.

### First compiled piece: causal transcript state through row 30

`lean/refine/AspisDigCausalState.lean` defines `causalStep` and `causalState`.
These are mathematical byte-state recurrences, not a change to the protocol
model. `causal_row_value` proves the actual causal sampler at each row 0..30
has that value. `transcript_causal_state` identifies the actual erased
transcript state after up to 31 rows with the recurrence. Public initialization
and the row-26 opening reseed are included symbolically; no concrete hash
recurrence is reduced. Full theorem statements:

```lean
theorem causal_row_value (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hb : ParseFact_rowBounds b parsed) (i : Nat) (hi : i < 31) :
    let P := AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub
      (msgsOf D E pub b parsed H) i
    (eval H ((AspisR33.protocolR33 D E).samp i P
      ((AspisR33.protocolR33 D E).msg b (msgsOf D E pub b parsed H) i P)).toProgram).2 =
      causalStep H pub b parsed i
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P))
```

```lean
theorem transcript_causal_state (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hb : ParseFact_rowBounds b parsed) (n : Nat) (hn : n ≤ 31) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (transcript D E pub b parsed H n) =
      causalState H pub b parsed n
```

Both are model normalization theorems, not yet a refinement of the returned
`Verified.transcript` or `Prepared.new` start state. Their sole proof premise
is the existing `ParseFact_rowBounds b parsed` (plus the displayed finite row
bound); D/E/pub/b/parsed/H are unrestricted values. Row bounds justify removing
`bounded` truncation and will be discharged from the packed parser at composition.
No source success, public validity, canonicality, oracle distribution or state
alignment is assumed. Both audits list only propext, Classical.choice, Quot.sound.

### Validation receipts

`P0-DIG-R15-COMPILES.json` records each exact target/command, source SHA-256,
source revision, LEAN_PATH, exit, wall time, peak RSS, swaps, stdout/stderr,
axioms output, admission, cgroup limits/events. Every launch checked HOLD;
all jobs ran sequentially through FV_CAP_G=8 fv_slot.sh with a 180-second
target timeout, `lean -j1 -M7000 -DElab.async=false`, MemoryHigh=6 GiB,
MemoryMax=8 GiB, MemorySwapMax=0. Objects were installed by rename and old
objects retained in DIG quarantine. No memory-pressure failure occurred.

| Target | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | --- | --- | --- |
| AspisDig | 0 | 0:03.26 | 2734064 | 0 |
| AspisDigSamplerDecode | 0 | 0:04.58 | 3118220 | 0 |
| AspisDigDivision | 0 | 0:05.95 | 3128596 | 0 |
| AspisDigDivisionSource | 0 | 0:03.86 | 3119888 | 0 |
| AspisDigSamplerBounds | 0 | 0:03.69 | 3112196 | 0 |
| AspisDigDivisionLoop | 0 | 0:03.86 | 3121336 | 0 |
| AspisDigDivisionRank | 0 | 0:09.11 | 3139892 | 0 |
| AspisDigWords | 0 | 0:03.67 | 3129048 | 0 |
| AspisDigQueryCandidates | 0 | 0:03.82 | 3120180 | 0 |
| AspisDigQueryScan | 0 | 0:04.97 | 3127908 | 0 |
| AspisDigQueryLoop | 0 | 0:04.26 | 3123596 | 0 |
| AspisDigBridge | 0 | 0:03.88 | 2746896 | 0 |
| AspisDigTranscript | 0 | 0:03.84 | 4178116 | 0 |
| AspisDigFrames | 0 | 0:07.07 | 4190152 | 0 |
| AspisDigSamplingSource | 0 | 0:03.82 | 4180436 | 0 |
| AspisDigQueriesSource | 0 | 0:19.36 | 4390756 | 0 |
| AspisDigQueryPairs | 0 | 0:05.64 | 4185136 | 0 |
| AspisDigRuntime | 0 | 0:05.00 | 4166364 | 0 |
| AspisDigQueriesModel | 0 | 0:09.66 | 4181396 | 0 |
| AspisDigDigitLoops | 0 | 0:05.31 | 3126112 | 0 |
| AspisDigWordRank | 0 | 0:05.11 | 3148496 | 0 |
| AspisDigSamplerValues | 0 | 0:06.43 | 4175564 | 0 |
| AspisDigScalarValues | 0 | 0:03.61 | 4172912 | 0 |
| AspisDigFinalRows | 0 | 0:03.79 | 4404772 | 0 |
| AspisDigPreparedReaders | 0 | 0:03.91 | 4421428 | 0 |
| AspisDigOperations | 0 | 0:03.61 | 4402580 | 0 |
| AspisDigMsgs | 0 | 0:03.64 | 4402620 | 0 |
| AspisDigMsgsAlignment | 0 | 0:03.79 | 4391028 | 0 |
| AspisDigMsgsSuppliers | 0 | 0:04.57 | 4411856 | 0 |
| AspisDigSemantic | 0 | 0:04.94 | 4175012 | 0 |
| AspisDigPublicInit | 0 | 0:03.31 | 4176880 | 0 |
| AspisDigCausalState | 0 | 0:03.01 | 4403780 | 0 |

The old oversized-public Guard lemmas are historical pre-correction results;
they are not revalidated or claimed in this corrected environment. Their
round-13 source/diagnostics remain in git history and the round-13 record.
Remaining: connect emitted semantic success to the causal state, compose
opening samplers through row 30, construct strict matching-data/input readers,
prove DigFact_readers at SemEndpoint's exact antecedents, and establish Fields
and full Guard with the corrected public parse. Status: target not yet established.

### Second compiled piece: native semantic sampling state

`lean/refine/AspisDigSemanticState.lean` supplies these local source-helper
statements (the definition `next` is the explicit absorbed/squeezed/advanced
state, not a proof field):

`AspisDigSemanticState.lean:16`:

```lean
theorem bytes_stateOfBytes (a : DigestBytes) : bytesOf (FinalRows.stateOfBytes a) = a
```

`AspisDigSemanticState.lean:29`:

```lean
theorem sample_success (H : Oracle) (self out : T) (row : U8)
    (framed : Slice U8) (block : DigestBytes)
    (h : r1_wire.SemanticTranscript.sample_block_validated (dig H) self row framed =
      .ok (.Ok block,out)) :
    row = self.next_row ∧ out = next H self row framed
```

`AspisDigSemanticState.lean:48`:

```lean
theorem semantic_success (H : Oracle) (self out : T)
    (record : r1_wire.ValidatedRecord) (q : aspis_core.field.QM31)
    (h : r1_wire.SemanticTranscript.semantic_validated (dig H) self record =
      .ok (.Ok q,out)) :
    record.row = self.next_row ∧ out = next H self record.row record.framed
```

`AspisDigSemanticState.lean:75`:

```lean
theorem circle_success (H : Oracle) (self out : T)
    (record : r1_wire.ValidatedRecord) (q : aspis_core.circle.SecureCirclePoint)
    (h : r1_wire.SemanticTranscript.circle_validated (dig H) self record =
      .ok (.Ok q,out)) :
    record.row = self.next_row ∧ out = next H self record.row record.framed
```

Every state producer theorem assumes only its displayed actual source-call
success. It proves the row equality and exact returned transcript, including
the original hash carrier and incremented row. The representation inverse
has no hypothesis. No model-prefix state, public parse, sampler distribution,
canonical input or source-refinement equation is assumed. These primitive
results do not yet connect verify_unobserved to causalState.

Schedule was recompiled once against the corrected environment (exit 0,
0:05.25, RSS 4405740 KiB, swaps 0). SemanticState attempts 1–3 failed
on syntax/Result-bind elaboration, with no memory-pressure event; retained
failed diagnostic audits containing sorryAx are not accepted evidence.
Attempt 4 (adding uncurry normalization after pair bind inversion) passed:
exit 0, 0:04.57, RSS 4422460 KiB, swaps 0. The cap and heartbeat settings
were unchanged. The first three successful final theorem audits list exactly
propext, Classical.choice, Quot.sound. The circle_success audit additionally
contains pinned FunsExternal_Template.lean:127 `core.result.Result.unwrap_or_else`,
trust-map row CoreOptionResultCombinators (HM-C), source caller
sampler.rs:145. It occurs through the source function referenced by the
statement; no behavioural property of it is used and no new contract is
assumed. Complete success/failure receipts and hashes are in R15-COMPILES.
Status: target not yet established.

### Third compiled piece: native records and begin

`lean/refine/AspisDigSemanticRecordState.lean:14` (local source-helper theorem):

```lean
theorem validated_record_success (p : r1_wire.Prefix) (row : U8)
    (vr : r1_wire.ValidatedRecord)
    (h : r1_wire.Prefix.validated_record p row = .ok (.Ok vr)) :
    vr = ⟨row,recordAt p row⟩
```

`lean/refine/AspisDigSemanticPrefixState.lean:18` (local source-helper theorem):

```lean
theorem begin_success (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (challenges : aspis_core.state_only_prefix.r0.Challenges)
    (h : r1_wire.begin (dig H) p t = .ok (.Ok challenges,out)) :
    out = beginRows.foldl (prefixStep H p) t
```

`recordAt` is the source record array entry with an unused empty default;
success proves that the actual indexed entry exists. `prefixStep` is the
previous `next` transition applied to that record. `beginRows` is exactly
[0,1,...,14] as native U8 values. Both statements retain only actual source
success as their proof premise. They establish no semantic arithmetic or
matching-data assertion, and do not assume a final or intermediate state
equation. Both audits contain exactly propext, Classical.choice, Quot.sound.

The first three combined PrefixState attempts failed at the generic native
record-index projection (Result bind association, then simplification of
U8-to-Usize cast values); no memory failure occurred. The generic lemma was
then isolated and compiled first: SemanticRecordState attempt 1 passed
(exit 0, 0:03.48, RSS 4417184 KiB, swaps 0). The dependent PrefixState attempt 4
passed (exit 0, 0:36.59, RSS 4599596 KiB, swaps 0). Limits were unchanged.
Failure diagnostics remain in the receipts; only the final audits are
accepted. Status: target not yet established.

### Fourth compiled piece: ten semantic rounds and no-wrap

`lean/refine/AspisDigSemanticRoundState.lean:13` (local source-helper):

```lean
theorem semantic_round_success (H : Oracle) (p : r1_wire.Prefix)
    (t out : T) (alpha alpha' : Array aspis_core.field.QM31 10#usize)
    (running running' : aspis_core.field.QM31) (round : Usize)
    (h : r1_semantic.semantic_round (dig H) p t alpha running round =
      .ok (.Ok (running',alpha',out))) :
    out = prefixStep H p t (U8.wrapping_add 15#u8 (UScalar.cast .U8 round))
```

`lean/refine/AspisDigSemanticRoundState.lean:62` (local source-helper):

```lean
theorem semantic_round_row (round : Usize) (h : round.val < 10) :
    (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val = 15 + round.val
```

`lean/refine/AspisDigSemanticRoundsState.lean:16` (local source-helper):

```lean
theorem semantic_rounds_success (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (running : aspis_core.field.QM31) (alpha : Array aspis_core.field.QM31 10#usize)
    (h : r1_semantic.semantic_rounds (dig H) p t = .ok (.Ok (running,alpha,out))) :
    out = roundRows.foldl (prefixStep H p) t
```

The arbitrary-round state result retains the actual emitted Usize-to-U8
cast and wrapping addition; semantic_round_row proves they are ordinary
addition for selected indices below ten, without PlatformWord64.
roundRows is exactly the native U8 list [15,...,24]. The other premises are
only the displayed successful source calls. No arithmetic boundary identity,
canonical field value, model reader or desired state alignment is assumed.
All three final audits list only propext, Classical.choice, Quot.sound.

RoundsState attempts 1/2 hit the default 200000-heartbeat limit while
`change` tried definitional equality through the state transition and row
cast. The generic source projection was isolated (RoundState attempt 1,
exit 0). The replacement keeps larger functions locally irreducible and
rewrites a named width-generic no-wrap fact. An intermediate fixed-numeral
`decide` attempt failed to reduce the opaque wrapping operation; the generic
row lemma's first attempt needed explicit U8 width/size rewrites. Final
RoundState attempt 3: exit 0, 0:03.62, RSS 4419304 KiB, swaps 0. Final
RoundsState attempt 4: exit 0, 0:06.56, RSS 4434812 KiB, swaps 0. No cap or
heartbeat limit was raised; no memory-pressure event occurred. Every
intermediate attempt, exact source hash, and diagnostic is retained.
Status: target not yet established.

### Fifth compiled piece: verify_finish_unobserved state

`lean/refine/AspisDigSemanticFinishState.lean:11` (local source-helper):

```lean
theorem prefix_circle_success (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (row : U8) (vr : r1_wire.ValidatedRecord) (q : aspis_core.circle.SecureCirclePoint)
    (hr : r1_wire.Prefix.validated_record p row = .ok (.Ok vr))
    (hc : r1_wire.SemanticTranscript.circle_validated (dig H) t vr = .ok (.Ok q,out)) :
    out = prefixStep H p t row
```

`lean/refine/AspisDigSemanticFinishState.lean:25` (local source-helper):

```lean
theorem verify_finish_success (H : Oracle)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (p : r1_wire.Prefix) (t : T)
    (challenges : aspis_core.state_only_prefix.r0.Challenges)
    (sem : r1_semantic.Verified Unit)
    (h : r1_semantic.verify_finish_unobserved (dig H) pub p t challenges = .ok (.Ok sem)) :
    sem.transcript = prefixStep H p
      (prefixStep H p (roundRows.foldl (prefixStep H p) t) 25#u8) 26#u8
```

These statements use only the displayed actual source success equations.
The verify_finish theorem handles the claims, terminal, masked-terminal and
circle checks by inversion of their actual successful control flow; it does
not assume any arithmetic identity or state equation. Its conclusion includes
the ten semantic rows followed by native circle rows 25 and 26, before the
opening reseed in Transcript.new. Attempts 1/2 failed on no-progress
simplification at already-reduced source branches; attempt 3 passed: exit 0,
0:07.19, peak RSS 4434908 KiB, swaps 0, unchanged cap/heartbeat limit.

The final prefix_circle_success audit has the three logical axioms and
`core.result.Result.unwrap_or_else` (CoreOptionResultCombinators, HM-C).
The final verify_finish_success audit additionally lists these pinned
externals, each matched to the verifier trust map:

| Emitted external | Trust row |
| --- | --- |
| alloc.collections.TryReserveError | AllocatorABICompilerSourceToELF + TrustedStd (type) |
| BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from | AllocatorABICompilerSourceToELF + TrustedStd |
| alloc.vec.Vec.into_boxed_slice | AllocatorABICompilerSourceToELF + TrustedStd |
| alloc.vec.Vec.try_reserve_exact | AllocatorABICompilerSourceToELF + TrustedStd |
| core.array.Array.map | CoreArraySliceOps (HM-D) |
| core.option.Option.Insts.CoreCmpPartialEqOption.eq | CoreOptionResultCombinators (HM-C) |
| core.ops.range.Range.Insts.CoreCloneClone.clone | TrustedStd |

All are declarations in pinned TypesExternal_Template/FunsExternal_Template;
the map is research's ASPIS-VERIFIER-TRUST-MAP-d634ff96a62.tsv. Their presence
comes from the actual source functions in the success antecedent. These
state projections use no behavioural property of any of them, so introduce
no external contract premise or new axiom. The successful audit contains
no other axiom, sorryAx or ofReduceBool. Status: target not yet established.

### Sixth compiled piece: actual verify_unobserved state and public initializer

`lean/refine/AspisDigPublicState.lean:15` (local source-helper):

```lean
theorem abstract_public_bytes (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (h : Semantic.absPublic pub = .ok (some mpub)) :
    ∃ out : alloc.vec.Vec U8,
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub =
        .ok (.Ok out) ∧ mpub.pubBytes = codecModelBytes (alloc.vec.Vec.deref out) ∧ mpub.tag = 2
```

`lean/refine/AspisDigPublicState.lean:32` (local source-helper):

```lean
theorem public_transcript_value (H : Oracle) (pub : Semantic.EmittedPublic)
    (mpub : Semantic.ModelPublic) (root : DigestBytes)
    (h : Semantic.absPublic pub = .ok (some mpub)) :
    r1_semantic.public_transcript (dig H) pub () root =
      .ok (.Ok (⟨bytesOf (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
        (FinalRows.stateOfBytes root))),(),0#u8⟩ : T))
```

`lean/refine/AspisDigSemanticVerifiedState.lean:19` (local source-helper):

```lean
theorem verified_state (H : Oracle) (pub : Semantic.EmittedPublic)
    (bytes : Slice U8) (sem : r1_semantic.Verified Unit)
    (h : r1_semantic.verify_unobserved (dig H) pub bytes () = .ok (.Ok sem)) :
    ∃ p : r1_wire.Prefix, ∃ initial : T,
      r1_wire.Prefix.parse bytes = .ok (.Ok p) ∧
      r1_semantic.public_transcript (dig H) pub () p.c1_root = .ok (.Ok initial) ∧
      sem.transcript = semanticRows.foldl (prefixStep H p) initial
```

`lean/refine/AspisDigSemanticVerifiedState.lean:59` (local source-helper):

```lean
theorem verified_public_state (H : Oracle) (pub : Semantic.EmittedPublic)
    (mpub : Semantic.ModelPublic) (bytes : Slice U8) (sem : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (h : r1_semantic.verify_unobserved (dig H) pub bytes () = .ok (.Ok sem)) :
    ∃ p : r1_wire.Prefix,
      r1_wire.Prefix.parse bytes = .ok (.Ok p) ∧
      sem.transcript = semanticRows.foldl (prefixStep H p)
        ⟨bytesOf (H (AspisR1.RawTranscriptFrameBytes.publicInit mpub.pubBytes
          (FinalRows.stateOfBytes p.c1_root))),(),0#u8⟩
```

`semanticRows` is beginRows ++ roundRows ++ [25,26]. The actual returned
Verified transcript now has the full native 27-record state, initialized
with exactly the checked abstraction's public bytes and native root. The
public length check follows from mpub.initFits (L=131072, below U32.max);
no public parse, canonicality or word-width hypothesis is added. Only the
displayed actual source success and checked public abstraction are retained.
These statements do not yet identify the native record recurrence with
msgsOf, nor construct matching data.

PublicState attempts 1–4 exposed only byte-carrier/map and slice-deref
normalization issues (including one missing optional map lemma, replaced
by direct pointwise Fin.ext); attempt 5 passed: exit 0, 0:04.55, peak RSS
4423480 KiB, swaps 0. VerifiedState attempt 1 passed: exit 0, 0:04.01,
peak RSS 4419872 KiB, swaps 0. All attempt inputs/outputs are retained.
The successful public helper audits have only the three logical axioms.
The two successful VerifiedState audits add exactly the eight pinned
externals already enumerated for verify_finish_success above, with the
same trust rows and no new behavioural contract. No other axiom occurs.
Status: target not yet established.

### Seventh compiled piece: semantic record/casual-state correspondence

`lean/refine/AspisDigCausalRecords.lean:13`:

```lean
theorem recordAt_bytes (p : r1_wire.Prefix) (row : U8) :
    codecModelBytes (recordAt p row) =
      ((p.records.val.map codecModelBytes)[row.val]?).getD []
```

`lean/refine/AspisDigCausalRecords.lean:31`:

```lean
theorem prefixStep_state (H : Oracle) (p : r1_wire.Prefix) (t : T) (row : U8) :
    FinalRows.stateOfBytes (prefixStep H p t row).state =
      recordStep H p row.val (FinalRows.stateOfBytes t.state)
```

`lean/refine/AspisDigCausalRecords.lean:39`:

```lean
theorem byteRow_val (n : Nat) (h : n < 256) : (byteRow n).val = n
```

`lean/refine/AspisDigCausalRecords.lean:42`:

```lean
theorem rowList_succ (n : Nat) : rowList (n+1) = rowList n ++ [byteRow n]
```

`lean/refine/AspisDigCausalRecords.lean:46`:

```lean
theorem fold_record_state (H : Oracle) (p : r1_wire.Prefix) (t : T)
    (n : Nat) (hn : n ≤ 27) :
    FinalRows.stateOfBytes ((rowList n).foldl (prefixStep H p) t).state =
      recordState H p n (FinalRows.stateOfBytes t.state)
```

`lean/refine/AspisDigCausalRecords.lean:59`:

```lean
theorem semanticRows_rowList : semanticRows = rowList 27
```

`lean/refine/AspisDigCausalRecords.lean:64`:

```lean
theorem verified_record_state (H : Oracle) (pub : Semantic.EmittedPublic)
    (mpub : Semantic.ModelPublic) (bytes : Slice U8) (sem : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (h : r1_semantic.verify_unobserved (dig H) pub bytes () = .ok (.Ok sem)) :
    ∃ p : r1_wire.Prefix, r1_wire.Prefix.parse bytes = .ok (.Ok p) ∧
      FinalRows.stateOfBytes sem.transcript.state =
        recordState H p 27 (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
          (FinalRows.stateOfBytes p.c1_root)))
```

`lean/refine/AspisDigCausalSemanticState.lean:18`:

```lean
theorem semanticRows_zero (fuel : Nat) (b : Bytes) (rs : List Bytes)
    (h : OraclePortCompactDraft.semanticRows (fuel+1) 0 b = some rs) :
    rs[0]?.getD [] = PublicInitFrame.emptyRecord
```

`lean/refine/AspisDigCausalSemanticState.lean:42`:

```lean
theorem parsed_zero (b : Bytes) (parsed : Parsed)
    (hp : AspisOneTx.parseSummed b = some parsed) :
    parsed.semantic[0]?.getD [] = PublicInitFrame.emptyRecord
```

`lean/refine/AspisDigCausalSemanticState.lean:58`:

```lean
theorem recordStep_row (H : Oracle) (b : Bytes) (p : r1_wire.Prefix)
    (i : Nat) (hi : i < 27) (s : State) :
    recordStep H p i s = (step H (H (RawTranscriptFrameBytes.absorb s i
      (rowBytes (storedView b (prefixParsed b p)) i)))).2
```

`lean/refine/AspisDigCausalSemanticState.lean:66`:

```lean
theorem record_state_causal (H : Oracle) (pub : LiteralTranscript.Public)
    (b : Bytes) (p : r1_wire.Prefix)
    (hp : AspisOneTx.parseSummed b = some (prefixParsed b p))
    (n : Nat) (hlo : 1 ≤ n) (hhi : n ≤ 26) :
    recordState H p n (H (RawTranscriptFrameBytes.publicInit pub.pubBytes (rootState b))) =
      causalState H pub b (prefixParsed b p) n
```

`lean/refine/AspisDigCausalSemanticState.lean:88`:

```lean
theorem record_state_reseed (H : Oracle) (pub : LiteralTranscript.Public)
    (b : Bytes) (p : r1_wire.Prefix)
    (hp : AspisOneTx.parseSummed b = some (prefixParsed b p)) :
    H (RawTranscriptFrameBytes.reseed pub.tag
      (recordState H p 27 (H (RawTranscriptFrameBytes.publicInit pub.pubBytes (rootState b))))) =
      causalState H pub b (prefixParsed b p) 27
```

recordAt_bytes, prefixStep_state and verified_record_state are local
source/helper projections. The other results normalize the existing model
by induction. prefixParsed is exactly the supplied b plus the native
Prefix's ordered record bytes; it has no proof fields. The semantic-row
model/source normalization assumes only actual parseSummed success at this
concrete byte-derived Parsed value. It proves row zero is the fixed empty
record, states through row 25 agree, and applying the single actual opening
reseed to the post-row-26 state yields causalState 27. No state equation,
reader success, arithmetic conclusion or public validity is assumed.

CausalRecords attempt 1 failed on empty-array notation normalization;
attempt 2 passed: exit 0, 0:04.97, peak RSS 4427336 KiB, swaps 0.
CausalSemanticState attempt 1 exposed Option bind normalization and
recursive simplification of causalState 27. The replacement unfolds only
the outer row-26 recurrence with conv_rhs, keeping all predecessor states
symbolic. Attempt 2 needed the five-byte empty-header equality. Attempt 3
passed: exit 0, 0:05.38, peak RSS 4423648 KiB, swaps 0. No limit was raised
and no memory-pressure event occurred. All audits have only the three
logical axioms, except verified_record_state, which has the same eight
pinned externals/trust rows as verified_state. Exact receipts retain all
intermediate failures and hashes.

Receipt source_revision identifies the base revision of each uncommitted
lane overlay; the separately recorded target SHA-256 identifies the exact
compiled source. The initial environment-closure receipts used the
content-identical merge identifier noted above. Later source commits are
identified in the repository history. Status: target not yet established.

### Eighth compiled piece: concrete semantic/opening causal join

`lean/refine/AspisDigPackedSemanticState.lean:16`:

```lean
theorem wide_view_variant (proof semantic y1 : Slice U8) (v : verifier.View)
    (h : verifier.candidate.wide_view proof semantic y1 = .ok (.Ok v)) : v.variant = .S2
```

`lean/refine/AspisDigPackedSemanticState.lean:40`:

```lean
theorem root_state_of_bytes (b : Bytes) (root : DigestBytes)
    (hr : root.val.map byteOf = slice b 16 32) :
    FinalRows.stateOfBytes root = rootState b
```

`lean/refine/AspisDigPackedSemanticState.lean:50`:

```lean
theorem native_opening_start (H : Oracle) (s : State) (variant : transport.Variant) :
    transcript.Transcript.new (dig H) () (bytesOf s) variant =
      .ok (⟨bytesOf (H (RawTranscriptFrameBytes.reseed
        (byteOf (AspisRefine.Transcript.variantTag variant)) s)),()⟩ : transcript.Transcript Unit)
```

`lean/refine/AspisDigPackedSemanticState.lean:62`:

```lean
theorem packed_semantic_opening_state
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (sem : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hsource : Parser.packedBufferedParsePath proof source)
    (hsem : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem)) :
    transcript.Transcript.new (dig H) () sem.transcript.state source.1.variant =
      .ok (⟨bytesOf (UnifiedSampler.stateOf SelectedTranscriptParams.params
        (transcript D E mpub (codecModelBytes proof)
          (Parser.abstractPackedParsed proof source) H 27)),()⟩ : transcript.Transcript Unit)
```

wide_view_variant, root_state_of_bytes and native_opening_start are
local source/helper results. packed_semantic_opening_state is a concrete
state refinement at the parser/semantic cut: the actual emitted Transcript.new
receives the actual Verified state and the actual source View's variant,
and returns the state of the actual msgsOf causal transcript after row 26.
The starting state, source S2 variant, native root bytes, exact ordered
semantic record bytes and the single opening reseed are all derived.

Retained hypotheses: the existing sliceArrayNe trust contract (used by
packed parser equivalence, CoreArraySliceOps HM-D); exact checked public
abstraction; exact packedBufferedParsePath source success; and exact
verify_unobserved source success. All are existing SemEndpoint/context
antecedents or the named emitted-external contract. There is no model
reader, matching-data, canonicality, public-parse or state-equation premise.
D/E are arbitrary model decoder/extractor values. This closes the semantic
prefix/opening constructor alignment; it does not yet compose the four
opening samples through row 30 or establish strict readers or Guard.

MsgsClaims and MsgsParser were recompiled once against the corrected
environment (exits 0, walls 0:04.22/0:03.65, RSS 4403324/4412516 KiB,
zero swaps). PackedSemanticState attempt 1 failed only on normalization of
Parser.modelByte versus byteOf/codecModelBytes; attempt 2 uses explicit
pointwise Fin equality and the byte-derived Parsed identity and passed:
exit 0, 0:04.93, RSS 4437252 KiB, zero swaps, unchanged limits.
The first three theorem audits have only the three logical axioms. The
concrete join has the eight previously mapped pinned externals plus the
pinned Slice.Insts.CoreCmpPartialEqArray.eq and
Slice.Insts.CoreCmpPartialEqArray.ne items (both CoreArraySliceOps HM-D)
from its explicit sliceArrayNe contract; all exact
constants are retained in the receipt. No new axiom or contract was added.
Status: target not yet established.

### Ninth compiled piece: parser-derived opening suppliers

`lean/refine/AspisDigPackedSuppliers.lean:13` (local source-helper):

```lean
theorem wide_view_suppliers (proof semantic y1 : Slice U8) (v : verifier.View)
    (hp : proof.val.length = 55815)
    (h : verifier.candidate.wide_view proof semantic y1 = .ok (.Ok v)) :
    v.y1 = y1 ∧ ∃ raw : Slice U8,
      ParseFact_inactiveBytes (codecModelBytes proof) raw ∧
      aspis_core.field.wide_exact.WideExact.from_le_bytes raw = .ok (some v.inactive) ∧
      ParseFact_round0 (codecModelBytes proof) v ∧
      ParseFact_foldedRoot (codecModelBytes proof) v ∧
      ParseFact_round1 (codecModelBytes proof) v ∧
      ParseFact_final (codecModelBytes proof) v
```

`lean/refine/AspisDigPackedSuppliers.lean:69` (local source-helper):

```lean
theorem packed_view_suppliers
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (hsource : Parser.packedBufferedParsePath proof source) :
    ParseFact_y1 (codecModelBytes proof) source.1 ∧ ∃ raw : Slice U8,
      ParseFact_inactiveBytes (codecModelBytes proof) raw ∧
      aspis_core.field.wide_exact.WideExact.from_le_bytes raw = .ok (some source.1.inactive) ∧
      ParseFact_round0 (codecModelBytes proof) source.1 ∧
      ParseFact_foldedRoot (codecModelBytes proof) source.1 ∧
      ParseFact_round1 (codecModelBytes proof) source.1 ∧
      ParseFact_final (codecModelBytes proof) source.1
```

These discharge the previous individual ParseFact supplier premises
for y1, inactive bytes/read, round0, folded root, round1 and final message.
wide_view_suppliers retains only the exact native width and actual wide_view
success; packed_view_suppliers derives that width and all projections from
actual packedBufferedParsePath under the existing sliceArrayNe contract.
Expanded y1 comes from the actual expand_values call. No serialized-field
or native/model payload equation is assumed. These are supplier projections,
not strict reader or acceptance claims.

Attempts 1/2 needed explicit Array.from_val/to_slice normalization on the
folded-root array and removal of an already-closed scalar-size subgoal.
Attempt 3 passed: exit 0, 0:05.73, peak RSS 4439308 KiB, swaps 0. Caps and
heartbeat limit unchanged. wide_view_suppliers uses only the three logical
axioms; packed_view_suppliers additionally lists the two pinned slice/array
eq/ne declarations (CoreArraySliceOps HM-D). No new contract or axiom.
Status: target not yet established.

### Tenth compiled piece: opening operation state and payload

`lean/refine/AspisDigOpeningStateOps.lean:14` (local source-helper):

```lean
theorem scalar_success_state (H : Oracle) (s : State) (row : U8) (hr : row.val < 96)
    (payload : Slice U8) (nonzero : Bool)
    (value : aspis_core.field.wide_exact.WideExact) (out : transcript.Transcript Unit)
    (h : transcript.Transcript.scalar (dig H) ⟨bytesOf s,()⟩ row payload nonzero = .ok (value,out)) :
    out = ⟨bytesOf (step H (H (RawTranscriptFrameBytes.absorb s row.val
      (FinalRows.framed payload)))).2,()⟩
```

`lean/refine/AspisDigOpeningStateOps.lean:28` (local source-helper):

```lean
theorem folds_s2 : transport.Variant.folds transport.Variant.S2 = .ok 2#usize
```

`lean/refine/AspisDigOpeningStateOps.lean:35` (local source-helper):

```lean
theorem second_alpha_payload (H : Oracle) (t : transcript.Transcript Unit)
    (v : verifier.View) (root : DigestBytes)
    (hv : v.variant = .S2) (hroot : v.folded_root = some root)
    (hlen : v.round1.val.length ≤ 224) :
    ∃ payload : Slice U8,
      verifier.second_alpha (dig H) t v =
        transcript.Transcript.scalar (dig H) t 30#u8 payload false ∧
      payload.val = root.val ++ v.round1.val
```

scalar_success_state projects both scalar modes' exact continuation
from actual source success, with the existing caller row bound below 96.
second_alpha_payload includes the actual Vec construction and two source
extensions, and derives exactly root ++ round1. Its hypotheses are the
S2 variant, actual native folded-root option, and native round1 size bound
224; the packed parser supplies each. It proves and uses the width-generic
32+224=256 no-wrap fact before allocation, and proves both Vec growth bounds.
folds_s2 derives the emitted enum comparison; no PlatformWord64 is used.
No desired state/frame equality or sampler value/distribution is assumed.
All three audits list only propext, Classical.choice, Quot.sound.

Attempts 1–3 exposed explicit scalar-value normalization, Vec value
rewrites, and the emitted enum discriminant comparison at ISize. Attempt 4
uses the named enum result and explicit no-wrap rewrite and passed: exit 0,
0:05.06, peak RSS 4442880 KiB, swaps 0. All source hashes, failures and
final audits retained. No cap/heartbeat change or memory-pressure failure.
Status: target not yet established.

### Eleventh compiled piece: actual Prepared causal state through row 30

`lean/refine/AspisDigPreparedCausalState.lean:15`:

```lean
theorem packed_viewSupplier_bytes
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (proof : Slice U8)
    (source : verifier.View × r1_wire.Prefix) (H : Oracle)
    (hsource : Parser.packedBufferedParsePath proof source)
    (i : Nat) (hlo : 27 ≤ i) (hhi : i < 33) :
    viewSupplier source.1 i = rowBytes (storedView (codecModelBytes proof)
      (Parser.abstractPackedParsed proof source)) i
```

`lean/refine/AspisDigPreparedCausalState.lean:37`:

```lean
theorem prepared_samples_causal_tail
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (sem : r1_semantic.Verified Unit) (out : Relation.PreparedSamples)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hsource : Parser.packedBufferedParsePath proof source)
    (hsem : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem))
    (h : Relation.preparedSamples (dig H) sem source.1 () = .ok (.Ok out)) :
    ∃ gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact,
      Relation.preparedSampleEnd (dig H) source.1
        ⟨bytesOf (causalState H mpub (codecModelBytes proof)
          (Parser.abstractPackedParsed proof source) 31),()⟩ 31#u8 gamma kappa alpha0 alpha1 =
        .ok (.Ok out)
```

packed_viewSupplier_bytes is a local source/byte supplier projection.
prepared_samples_causal_tail is the concrete causal-prefix state refinement:
the actual Prepared sampler success implies an actual query/rho-tail call
whose incoming state is the actual msgsOf causal state after row 30.
The scalar source success equations, native inactive writer, emitted S2 fold
count and second-alpha payload are all used. The earlier four sampler values
remain actual native values; no field-value matching claim is made here.

Hypotheses are exactly the existing sliceArrayNe external contract, checked
public abstraction, packed source-parser success, semantic verifier success,
and actual preparedSamples success. The last is extracted from Prepared.new
by the round-14 prepared_new_sampler_fields theorem. No state equation,
frame equation, canonicality, model reader or matching-data fact is assumed.
This closes requested item (1), causal state alignment through row 30.

Attempt 1 failed only on explicit to_slice normalization of the actual
folded-root array. Attempt 2 passed: exit 0, 0:04.98, peak RSS 4446984 KiB,
swaps 0. Hash states stay symbolic; causalState and the query/rho tail are
locally irreducible during source inversion. No limit was raised. The final
axioms audits contain only logical axioms and already mapped pinned
externals (the eight semantic producer externals and the two CoreArraySliceOps
eq/ne declarations). Exact audit outputs are retained in the receipt.
Remaining: strict matching-data and input witness, exact DigFact_readers,
and corrected Fields/full Guard. Status: target not yet established.

### Twelfth compiled piece: pointwise causal query output

`lean/refine/AspisDigQueryPointwise.lean:25` (model theorem):

```lean
theorem pairState_succ (H : Bytes → State) (s : State) (n : Nat) :
    pairState H s (n+1) = pairState H (step H s).2 n
```

`lean/refine/AspisDigQueryPointwise.lean:31` (model theorem):

```lean
theorem pairBlocks_succ (H : Bytes → State) (s : State) (n : Nat) :
    pairBlocks H s (n+1) = (step H s).1 :: pairBlocks H (step H s).2 n
```

`lean/refine/AspisDigQueryPointwise.lean:37` (model theorem):

```lean
theorem pairAdvances_succ (H : Bytes → State) (s : State) (n : Nat) :
    pairAdvances H s (n+1) = (step H s).2 :: pairAdvances H (step H s).2 n
```

`lean/refine/AspisDigQueryPointwise.lean:45` (model theorem):

```lean
theorem scanOut_pointwise (H : Bytes → State) (n : Nat) (s : State)
    (q : Q22WordScan.ScanState) :
    Q22.scanOut n q (pairBlocks H s n) (pairAdvances H s n) s =
      (Q22SamplerProgram.loopRun H n s q).2
```

`lean/refine/AspisDigQueryPointwise.lean:61` (model theorem):

```lean
theorem query_pairState (H : Bytes → State) (s : State) (n : Nat) :
    QuerySampler.state SelectedTranscriptParams.params (fun a => H a.toBytes) s n = pairState H s n
```

`lean/refine/AspisDigQueryPointwise.lean:69` (model theorem):

```lean
theorem query_result_pointwise (H : Bytes → State) (s : State) :
    QueryFirstRead.result SelectedTranscriptParams.params (fun a => H a.toBytes)
      (QuerySampler.state SelectedTranscriptParams.params (fun a => H a.toBytes) s) =
        (Q22SamplerProgram.challengeRun H s).2
```

`lean/refine/AspisDigQueryPointwise.lean:81` (model theorem):

```lean
theorem model_query_value (H : Bytes → State) (P : LiteralTranscript.Prefix)
    (m : SelectedTranscriptParams.Message) :
    (eval H (LiteralByteSampler.samp 31 P (.payload m)).toProgram).2 =
      let a := H (RawTranscriptFrameBytes.absorb
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P)) 31 m.val)
      let qr := (Q22SamplerProgram.challengeRun H a).2
      (TranscriptView.Value.queries qr.1,qr.2)
```

pairState/pairBlocks/pairAdvances are the raw-byte squeeze/advance
streams. The generic scanOut theorem proves the eager paired-input scan
and the early-stop Q22 value have the same ordered index result and selected
continuation, including exhaustion. The last theorem instantiates the actual
causal model sampler at row 31. None has an oracle distribution, scan success,
query legality or source correspondence premise. They assert value/state
agreement, not equality of an eager and early-stop query log. The actual
model program and its eager query log remain unchanged.

Attempt 1 needed staged stream-shift rewrites (before unfolding pairState)
and the explicit already-proved D≥5 sampler bound. Attempt 2 passed: exit 0,
0:13.64, peak RSS 4418668 KiB, swaps 0, unchanged resource/heartbeat settings.
All seven final audits contain only permitted logical axioms; no external
occurs. Status: target not yet established.

### Thirteenth compiled piece: strict low/wide payload coverage

`lean/refine/AspisDigStrictLowPayload.lean:15`:

```lean
theorem codec_bytes_map (s : Slice U8) : codecModelBytes s = s.val.map byteOf
```

`lean/refine/AspisDigStrictLowPayload.lean:24`:

```lean
theorem sourceSlice_bytes (b : Bytes) (h : b.length ≤ Usize.max) :
    codecModelBytes (sourceSlice b h) = b
```

`lean/refine/AspisDigStrictLowPayload.lean:36`:

```lean
theorem native_padded_low_decode (c : Slice U8) (hc : c.val.length = 16)
    (hcanon : canonical (Parser.modelBytes c)) :
    ∃ x : SemanticCoefficientCodec.LowWide,
      SemanticCoefficientCodec.decodeLow (codecModelBytes (Parser.paddedValueSlice c hc)) = some x
```

`lean/refine/AspisDigStrictLowPayload.lean:52`:

```lean
theorem padded_low_decode (b : Bytes) (hl : b.length = 16) (hc : canonical b) :
    ∃ x : SemanticCoefficientCodec.LowWide,
      SemanticCoefficientCodec.decodeLow (b ++ List.replicate 16 0) = some x
```

`lean/refine/AspisDigStrictSequences.lean:14`:

```lean
theorem canonical_wide_decode (b : Bytes) (hl : b.length = 32) (hc : canonical b) :
    ∃ x, FoldedLeafCodec.decodeWide b = some x
```

`lean/refine/AspisDigStrictSequences.lean:27`:

```lean
theorem canonical_wide_sequence (b : Bytes) (n : Nat)
    (hl : b.length = 32*n) (hc : canonical b) :
    ∃ xs : Fin n → FoldedLeafCodec.Wide,
      SelectedFieldSequenceCodec.decodeWide n b = some xs
```

`lean/refine/AspisDigStrictSequences.lean:45`:

```lean
theorem expanded_low_sequence (b : Bytes) (n : Nat)
    (hl : b.length = 16*n) (hc : canonical b) :
    ∃ xs : Fin n → SemanticCoefficientCodec.LowWide,
      SelectedFieldSequenceCodec.decodeLow n (expand n b) = some xs
```

The byte conversion and native padded decoder results are local source
helpers. padded_low_decode and the sequence results establish strict model
decoder existence on exact-width canonical compact/wide inputs. The low-wide
upper coordinate is proved zero from the actual padded native decoder.
Sequence lengths remain symbolic; ordered values are constructed from each
exact canonical chunk, then the existing encoder/decoder laws are applied.
No reader success, polynomial equality, native/model field equation or
distributional fact is assumed. Exact widths/canonicality are parser-domain
preconditions; they remain to be derived at each transcript row in the
reader composition. sourceSlice preserves every byte and is used only on
representable 16/32-byte chunks, independently of PlatformWord64.

StrictLowPayload attempts 1–3 fixed a Byte namespace ambiguity and symbolic
map-composition/identity normalization. Attempt 4 passed: exit 0, 0:04.11,
peak RSS 4443396 KiB, swaps 0. StrictSequences attempt 1 passed: exit 0,
0:03.83, peak RSS 4440428 KiB, swaps 0. All seven audits contain only
permitted logical axioms. No new contract, axiom, cap or heartbeat change.
Status: target not yet established.

### Fourteenth compiled piece: strict semantic/circle row shapes

`lean/refine/AspisDigStrictSemanticRecords.lean:33` (model theorem):

```lean
theorem strict_record_shape (row : Nat) (hr : row < 27) (c : Bytes)
    (hlen : c.length = if 14 ≤ row then (rowShape row).2/2 else (rowShape row).2)
    (hcanon : 14 ≤ row → canonical c) : StrictRecord row (logicalFrame row c)
```

StrictRecord selects the existing SemanticRecordCodec at rows 0..24 and
the existing CircleRecordCodec at rows 25/26. It is a proved output
predicate, never an assumed contract. logicalPayload/logicalFrame reproduce
the compact parser's expansion and original tagged length frame. The
theorem constructs actual typed payloads for every covered shape, including
C2's arbitrary 32-byte root, the mask-sum low-wide, 28 semantic coefficients,
all 116 first-circle values and all 29 second-circle values. The only proof
preconditions are the concrete row bound, exact compact payload width and
canonicality for rows at/after 14. No strict reader success or matching-data
fact is assumed. Parser composition discharges these preconditions next.

Attempt 1 failed on a nonexistent qualified stateOfBytes name and implicit
CircleRecordCodec.count elaboration/recursion. The replacement constructs
the state from the actual exact-width decoder, gives explicit circle row
arguments, and uses the same backward.isDefEq.respectTransparency=false
(and .types=false) elaboration settings already used by the source byte
codec helpers. These options affect elaboration only; the proof is kernel
checked. Attempt 2 needed the local root-payload definition in simplification.
Attempt 3 passed: exit 0, 0:04.55, peak RSS 4444156 KiB, swaps 0. No memory,
heartbeat or recursion limit was raised. The final audit contains only
propext, Classical.choice, Quot.sound. Status: target not yet established.

### Fifteenth compiled piece: strict parser records through row 32

`lean/refine/AspisDigStrictSemanticParse.lean:12` (model theorem):

```lean
theorem row_size_aligned (row : Nat) :
    (rowShape row).2 = 32*((rowShape row).2/32)
```

`lean/refine/AspisDigStrictSemanticParse.lean:17` (model theorem):

```lean
theorem logicalPayload_length (row : Nat) (c : Bytes)
    (hl : c.length = if 14 ≤ row then (rowShape row).2/2 else (rowShape row).2) :
    (logicalPayload row c).length = (rowShape row).2
```

`lean/refine/AspisDigStrictSemanticParse.lean:28` (model theorem):

```lean
theorem logicalFrame_header (row : Nat) (c : Bytes)
    (hl : c.length = if 14 ≤ row then (rowShape row).2/2 else (rowShape row).2) :
    logicalFrame row c =
      (⟨(rowShape row).1%256,Nat.mod_lt _ (by decide)⟩ :: le32 (rowShape row).2) ++
        logicalPayload row c
```

`lean/refine/AspisDigStrictSemanticParse.lean:38` (model theorem):

```lean
theorem semanticRows_strict (fuel row : Nat) (b : Bytes) (rs : List Bytes)
    (hbound : row+fuel ≤ 27)
    (h : OraclePortCompactDraft.semanticRows fuel row b = some rs) :
    ∀ i, i < fuel → StrictRecord (row+i) (rs[i]?.getD [])
```

`lean/refine/AspisDigStrictSemanticParse.lean:93` (model theorem):

```lean
theorem parsed_strict_records (b : Bytes) (parsed : Parsed)
    (hp : AspisOneTx.parseSummed b = some parsed) :
    ∀ i, i < 27 → StrictRecord i (parsed.semantic[i]?.getD [])
```

`lean/refine/AspisDigStrictOpeningParse.lean:15` (model theorem):

```lean
theorem canonical_subslice (b : Bytes) (start count : Nat)
    (hb : 4*start+4*count ≤ b.length) (hc : canonical b) :
    canonical (slice b (4*start) (4*count))
```

`lean/refine/AspisDigStrictOpeningParse.lean:24` (model theorem):

```lean
theorem parsed_scan (b : Bytes) (parsed : Parsed)
    (hp : AspisOneTx.parseSummed b = some parsed) : scan b
```

`lean/refine/AspisDigStrictOpeningParse.lean:34` (model theorem):

```lean
theorem slice_adjacent (b : Bytes) (off n m : Nat) :
    slice b off n ++ slice b (off+n) m = slice b off (n+m)
```

`lean/refine/AspisDigStrictOpeningParse.lean:42` (model theorem):

```lean
theorem length_frame (b : Bytes) : framed b = LengthFrameCodec.frame b
```

`lean/refine/AspisDigStrictOpeningParse.lean:50` (model theorem):

```lean
theorem opening_row_bytes (parsed : Parsed) (row : OpeningRecordCodec.Row) :
    rowBytes parsed (openingIndex row) = (match row with
      | .gamma => framed (expand 29 (slice parsed.wire 7031 464))
      | .kappa => framed (slice parsed.wire 7495 32)
      | .first => framed (slice parsed.wire 7527 224)
      | .second => framed (slice parsed.wire 7751 256)
      | .final => framed (slice parsed.wire 8007 2048)
      | .rho => framed [])
```

`lean/refine/AspisDigStrictOpeningParse.lean:62` (model theorem):

```lean
theorem parsed_opening_records (b : Bytes) (parsed : Parsed)
    (hp : AspisOneTx.parseSummed b = some parsed) :
    ∀ row, ∃ p : OpeningRecordCodec.Payload row,
      OpeningRecordCodec.decode row (rowBytes parsed (openingIndex row)) = some p
```

The compact parser now implies strict decoder existence for every
semantic/circle record and every opening record through rho. The hypotheses
of the two parsed_* results are only actual parseSummed success. Header
lengths, padding, canonical subwindows, folded-root bytes and original
coefficient order are proved from that success, never supplied as a reader
premise. openingIndex is exactly gamma=27, kappa=28, first=29, second=30,
final=31, rho=32. No arithmetic or matching-data conclusion is asserted by
these payload-decoding results. They will be composed with actual typed
transcript entries next.

SemanticParse attempts 1–3 fixed split order for the parser's compact-length
if, extraction of canonicality from successful guards, and safe elimination
of the returned row-list equality. Attempt 4 passed: exit 0, 0:05.64, peak
RSS 4449340 KiB, swaps 0. OpeningParse attempts 1–3 fixed the returned-wire
length rewrite and isolated the six small row selectors into opening_row_bytes
(the only numeric normalization is of row selector comparisons below 33).
Dependent Payload aliases use the same elaboration transparency settings as
the strict semantic codec result. Attempt 4 passed: exit 0, 0:04.51, RSS
4449708 KiB, swaps 0. No cap, heartbeat or recursion limit changed. All
eleven final audits use only permitted logical axioms. No external contract
is introduced. Status: target not yet established.

### Sixteenth compiled piece: actual typed entries and strict-reader components

`lean/refine/AspisDigCausalEntries.lean:15` (model transcript/reader theorem):

```lean
theorem transcript_entry_value (pr : AspisR33.ProtocolR33) (b : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (n i : Nat) (hi : i < n) :
    let P := AspisR33.transcriptR33 pr b H pub pf i
    (AspisR33.transcriptR33 pr b H pub pf n).rounds[i]? =
      some (pr.msg b pf i P,(eval H (pr.samp i P (pr.msg b pf i P)).toProgram).2)
```

`lean/refine/AspisDigCausalEntries.lean:36` (model transcript/reader theorem):

```lean
theorem erased_entry_value (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (n i : Nat) (hi : i < n) (h33 : i < 33) :
    let P := AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub
      (msgsOf D E pub b parsed H) i
    (transcript D E pub b parsed H n).rounds[i]? =
      some (LiteralTranscript.erase (msgsOf D E pub b parsed H i),
        (eval H (LiteralByteSampler.samp i P (msgsOf D E pub b parsed H i)).toProgram).2)
```

`lean/refine/AspisDigCausalEntries.lean:54` (model transcript/reader theorem):

```lean
theorem transcript_ordinary (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hb : ParseFact_rowBounds b parsed) (n i : Nat) (hi : i < n) (h31 : i < 31) :
    ∃ m x s, (transcript D E pub b parsed H n).rounds[i]? = some (m,(TranscriptView.Value.ordinary x,s))
```

`lean/refine/AspisDigCausalEntries.lean:76` (model transcript/reader theorem):

```lean
theorem typedRows_entry (parsed : Parsed) (q : Fin 22 → Fin 262144)
    (tr : RawCutTranscriptRun.ErasedPrefix) (i : Nat)
    (m : RawCutTranscriptRun.ErasedMessage) (c : LiteralTranscript.Challenge)
    (h : tr.rounds[i]? = some (m,c)) :
    (OraclePortStoredDecisionDraftC4.typedRows parsed q tr)[i]? =
      some (OraclePortStoredDecisionDraftC4.restore (OraclePortStoredDecisionDraftC4.words parsed q) i m,c)
```

`lean/refine/AspisDigTypedEntries.lean:18` (model transcript/reader theorem):

```lean
theorem readRows_length (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) : (readRows D E pub b parsed H q).length = 33
```

`lean/refine/AspisDigTypedEntries.lean:24` (model transcript/reader theorem):

```lean
theorem readRows_entry (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (i : Nat) (hi : i < 33)
    (m : RawCutTranscriptRun.ErasedMessage) (c : LiteralTranscript.Challenge)
    (h : (transcript D E pub b parsed H 40).rounds[i]? = some (m,c)) :
    (readRows D E pub b parsed H q)[i]? = some (restore (words parsed q) i m,c)
```

`lean/refine/AspisDigTypedEntries.lean:33` (model transcript/reader theorem):

```lean
theorem restore_valid (w : CanonicalCutEnrichedTranscript.Words) (i : Nat)
    (m : RawCutTranscriptRun.ErasedMessage) (hi : i < 33)
    (hv : UnifiedSampler.messageValid i m) : LiteralTranscript.valid i (restore w i m)
```

`lean/refine/AspisDigTypedEntries.lean:49` (model transcript/reader theorem):

```lean
theorem record_restore (w : CanonicalCutEnrichedTranscript.Words) (i : Nat)
    (m : SelectedTranscriptParams.Message) :
    LiteralSemanticCodecBridge.record (restore w i (.payload m)) = m.val
```

`lean/refine/AspisDigTypedEntries.lean:55` (model transcript/reader theorem):

```lean
theorem readRows_zero (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) :
    ∃ c, (readRows D E pub b parsed H q)[0]? =
      some (.initial (rootState b) (words parsed q).c1,c)
```

`lean/refine/AspisDigTypedEntries.lean:67` (model transcript/reader theorem):

```lean
theorem readRows_payload (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (hb : ParseFact_rowBounds b parsed)
    (i : Nat) (hlo : 0 < i) (hhi : i < 33) :
    ∃ c, (readRows D E pub b parsed H q)[i]? = some
      (restore (words parsed q) i (.payload ⟨rowBytes (storedView b parsed) i,hb i hlo hhi⟩),c)
```

`lean/refine/AspisDigTypedEntries.lean:77` (model transcript/reader theorem):

```lean
theorem readRows_ordinary (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (hb : ParseFact_rowBounds b parsed)
    (i : Nat) (hi : i < 31) :
    ∃ m x s, (readRows D E pub b parsed H q)[i]? = some (m,(TranscriptView.Value.ordinary x,s))
```

`lean/refine/AspisDigTypedEntries.lean:86` (model transcript/reader theorem):

```lean
theorem readRows_semantic_message (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (hp : AspisOneTx.parseSummed b = some parsed)
    (i : Nat) (hi : i < 25) :
    ∃ m c p, (readRows D E pub b parsed H q)[i]? = some (m,c) ∧
      LiteralSemanticPrefix.parseMessage LiteralOpeningView.eK ⟨i,hi⟩ m = some p
```

`lean/refine/AspisDigTypedEntries.lean:120` (model transcript/reader theorem):

```lean
theorem semantic_read_exists (offset : Nat)
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hb : offset+rs.length ≤ 25)
    (ready : ∀ i (hi : i < rs.length), ∃ m c p x s,
      rs[i]? = some (m,c) ∧
      LiteralSemanticPrefix.parseMessage LiteralOpeningView.eK ⟨offset+i,by omega⟩ m = some p ∧
      c = (TranscriptView.Value.ordinary x,s)) :
    ∃ out, LiteralSemanticPrefix.read LiteralOpeningView.eK offset rs = some out
```

`lean/refine/AspisDigStrictReaderComponents.lean:13` (model transcript/reader theorem):

```lean
theorem parsed_storedView (b : Bytes) (parsed : Parsed)
    (hp : AspisOneTx.parseSummed b = some parsed) : storedView b parsed = parsed
```

`lean/refine/AspisDigStrictReaderComponents.lean:19` (model transcript/reader theorem):

```lean
theorem readRows_ordinaryAt (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (hp : AspisOneTx.parseSummed b = some parsed)
    (i : Nat) (hi : i < 31) :
    ∃ x, LiteralChallengeRead.ordinaryAt (readRows D E pub b parsed H q) i = some x
```

`lean/refine/AspisDigStrictReaderComponents.lean:27` (model transcript/reader theorem):

```lean
theorem readRows_words (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (hp : AspisOneTx.parseSummed b = some parsed) :
    LiteralTranscript.c1At (readRows D E pub b parsed H q) = some (words parsed q).c1 ∧
    LiteralTranscript.c2At (readRows D E pub b parsed H q) = some (words parsed q).c2 ∧
    LiteralTranscript.vAt (readRows D E pub b parsed H q) = some (words parsed q).final
```

`lean/refine/AspisDigStrictReaderComponents.lean:44` (model transcript/reader theorem):

```lean
theorem readRows_readAt {A : Type} (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (hp : AspisOneTx.parseSummed b = some parsed)
    (i : Nat) (hlo : 0 < i) (hhi : i < 33) (decode : Bytes → Option A) (a : A)
    (hd : decode (rowBytes parsed i) = some a) :
    LiteralOpeningStages.readAt (readRows D E pub b parsed H q) i decode = some a
```

`lean/refine/AspisDigStrictReaderComponents.lean:64` (model transcript/reader theorem):

```lean
theorem readRows_semantic_prefix (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (hp : AspisOneTx.parseSummed b = some parsed) :
    ∃ semantic, LiteralSemanticPrefix.read LiteralOpeningView.eK 0
      ((readRows D E pub b parsed H q).take 25) = some semantic
```

These results derive the actual erased and restored entries, ordinary challenges, strict semantic-prefix read, word slots and payload readAt values. Actual parseSummed success is the only parsing premise; row bounds are derived from it. Generic readAt accepts a payload decode already proved by the strict codec theorems; the concrete reader discharges it. No native success, Guard, input existence or matching-data conclusion is assumed. They do not prove arithmetic matching or EquationEndpoint. All final audits use only propext, Classical.choice and Quot.sound. CausalEntries attempt 1 and TypedEntries attempts 1–2 were elaboration diagnostics; successful attempts 2 and 3 plus StrictReaderComponents attempt 1 are recorded with exact commands, source hashes, base revisions, corrected LEAN_PATH, zero exits, wall/RSS/swap and audit output in P0-DIG-R15-COMPILES.json. No resource limit changed.

### Seventeenth compiled piece: strict matching-data reader

`lean/refine/AspisDigOpeningViewRead.lean:7` (model reader theorem):

```lean
theorem opening_view_exists
    (rs : LiteralAcceptanceTerminal.TranscriptRounds)
    (hlen : (rs.take 25).length = 25)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (hc1 : LiteralTranscript.c1At rs = some c1)
    (hc2 : LiteralTranscript.c2At rs = some c2)
    (semantic : List (R0P.Mask.SemMsgZ LiteralSemanticPrefix.E × LiteralSemanticPrefix.E))
    (hs : LiteralSemanticPrefix.read LiteralOpeningView.eK 0 (rs.take 25) = some semantic)
    (z0 z1 : LiteralChallengeRead.E)
    (hz0 : LiteralChallengeRead.ordinaryAt rs 25 = some z0)
    (hz1 : LiteralChallengeRead.ordinaryAt rs 26 = some z1) :
    ∃ v, LiteralOpeningView.read rs = some v
```

`lean/refine/AspisDigStrictReaders.lean:14` (model reader theorem):

```lean
theorem strict_matching_read (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (hp : AspisOneTx.parseSummed b = some parsed) :
    ∃ data, LiteralMatchingData.read (readRows D E pub b parsed H q) = some data
```

strict_matching_read proves the existing LiteralMatchingData.read succeeds on (typedRows parsed q (transcript ... 40)).take 33, the exact strict reader expression in SemEndpoint. Its sole non-parameter hypothesis is actual parseSummed success. It proves no arithmetic matching equations or native RelationInputs. The generic opening_view_exists premises are the actual component reader equations and fixed first-25 length, all discharged in strict_matching_read. No Guard, Fields, input witness, public parse or native success is assumed.

StrictReaders attempts 1–4 encountered component elaboration issues and then deterministic 200000-heartbeat normalization while using the concrete causal transcript under a dependent match. The replacement isolates the same match into opening_view_exists over an arbitrary row list; it never unfolds the transcript or raises a limit. OpeningViewRead attempt 1 corrected the two distinct existing C1Word/C2Word types. Final OpeningViewRead attempt 2 and StrictReaders attempt 5 passed (wall 0:05.54 / 0:06.34, RSS 4440544 / 4445816 KiB, swap 0). Both final audits list only propext, Classical.choice, Quot.sound. Exact commands, hashes, base revisions and corrected path are in the compile JSON.

### Eighteenth compiled piece: causal query/rho entries, Fields, Guard and input

`lean/refine/AspisDigTailEntries.lean:23` (model transcript/reader theorem):

```lean
theorem msgsOf_tail_payload (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (i : Nat) (hi : i = 31 ∨ i = 32) :
    msgsOf D E pub b parsed H i = .payload (bounded (rowBytes (storedView b parsed) i))
```

`lean/refine/AspisDigTailEntries.lean:33` (model transcript/reader theorem):

```lean
theorem state_after_row (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State) (i : Nat) :
    let pr := AspisR33.protocolR33 D E
    let P := AspisR33.transcriptR33 pr b H pub (msgsOf D E pub b parsed H) i
    UnifiedSampler.stateOf SelectedTranscriptParams.params (transcript D E pub b parsed H (i+1)) =
      (eval H (pr.samp i P (pr.msg b (msgsOf D E pub b parsed H) i P)).toProgram).2.2
```

`lean/refine/AspisDigTailEntries.lean:44` (model transcript/reader theorem):

```lean
theorem query_sampler_value (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hb : ParseFact_rowBounds b parsed) :
    let P := AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub (msgsOf D E pub b parsed H) 31
    (eval H (LiteralByteSampler.samp 31 P (msgsOf D E pub b parsed H 31)).toProgram).2 =
      (TranscriptView.Value.queries (queryTail H pub b parsed).1,(queryTail H pub b parsed).2)
```

`lean/refine/AspisDigTailEntries.lean:57` (model transcript/reader theorem):

```lean
theorem query_entry (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hb : ParseFact_rowBounds b parsed) (n : Nat) (hn : 31 < n) :
    (transcript D E pub b parsed H n).rounds[31]? = some
      (LiteralTranscript.erase (msgsOf D E pub b parsed H 31),
        (TranscriptView.Value.queries (queryTail H pub b parsed).1,(queryTail H pub b parsed).2))
```

`lean/refine/AspisDigTailEntries.lean:68` (model transcript/reader theorem):

```lean
theorem query_state (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hb : ParseFact_rowBounds b parsed) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params (transcript D E pub b parsed H 32) =
      (queryTail H pub b parsed).2
```

`lean/refine/AspisDigTailEntries.lean:81` (model transcript/reader theorem):

```lean
theorem model_rho_value (H : Bytes → State) (P : LiteralTranscript.Prefix)
    (m : SelectedTranscriptParams.Message) :
    (eval H (LiteralByteSampler.samp 32 P (.payload m)).toProgram).2 =
      let a := H (RawTranscriptFrameBytes.absorb
        (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P)) 32 m.val)
      (TranscriptView.Value.ordinary (R0P.SemSource.semChal (step H a).1),(step H a).2)
```

`lean/refine/AspisDigTailEntries.lean:91` (model transcript/reader theorem):

```lean
theorem rho_entry (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hb : ParseFact_rowBounds b parsed) (n : Nat) (hn : 32 < n) :
    (transcript D E pub b parsed H n).rounds[32]? = some
      (LiteralTranscript.erase (msgsOf D E pub b parsed H 32),
        (TranscriptView.Value.ordinary (rhoTail H pub b parsed).1,(rhoTail H pub b parsed).2))
```

`lean/refine/AspisDigReaderGuard.lean:17` (model transcript/reader theorem):

```lean
theorem msgsOf_schedule_shape (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (i : Nat) (hi : i < 33) :
    UnifiedSampler.messageValid i (LiteralTranscript.erase (msgsOf D E pub b parsed H i))
```

`lean/refine/AspisDigReaderGuard.lean:31` (model transcript/reader theorem):

```lean
theorem transcript_schedule (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) (H : Bytes → State) :
    D0ScheduleAdmission.Schedule (AspisOneTx.take33 (transcript D E pub b parsed H 40))
```

`lean/refine/AspisDigReaderGuard.lean:48` (model transcript/reader theorem):

```lean
theorem transcript_fields (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hp : AspisOneTx.parseSummed b = some parsed)
    (decoded : R0P.Public SemanticPublicWire.M31)
    (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some decoded)
    (qs : List Nat) (hq : (queryTail H pub b parsed).1 = .ok qs) :
    ∃ i, D0InstanceAdmission.Fields
      (AspisOneTx.take33 (transcript D E pub b parsed H 40)) i
```

`lean/refine/AspisDigReaderGuard.lean:73` (model transcript/reader theorem):

```lean
theorem transcript_guard (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hp : AspisOneTx.parseSummed b = some parsed)
    (decoded : R0P.Public SemanticPublicWire.M31)
    (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some decoded)
    (htag : pub.tag = 2)
    (qs : List Nat) (hq : (queryTail H pub b parsed).1 = .ok qs) :
    OraclePortAdmission.Guard
      (AspisOneTx.take33 (transcript D E pub b parsed H 40))
```

`lean/refine/AspisDigInputWitness.lean:12` (model transcript/reader theorem):

```lean
theorem typedRows_take33 (parsed : Parsed) (q : Fin 22 → Fin 262144)
    (tr : RawCutTranscriptRun.ErasedPrefix) :
    typedRows parsed q (AspisOneTx.take33 tr) = (typedRows parsed q tr).take 33
```

`lean/refine/AspisDigInputWitness.lean:20` (model transcript/reader theorem):

```lean
theorem actual_input_exists (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hp : AspisOneTx.parseSummed b = some parsed)
    (decoded : R0P.Public SemanticPublicWire.M31)
    (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some decoded)
    (qs : List Nat) (hq : (queryTail H pub b parsed).1 = .ok qs)
    (q : Fin 22 → Fin 262144) (hd : LiteralQueryRead.decode qs = some q) :
    ∃ i,
      OraclePortSelectedDraft.queries (AspisOneTx.take33 (transcript D E pub b parsed H 40)) = some q ∧
      input parsed q (AspisOneTx.take33 (transcript D E pub b parsed H 40)) = some i ∧
      LiteralMatchingData.read (readRows D E pub b parsed H q) = some i.data ∧
      LiteralQueryRead.decode i.queryBytes = some q ∧
      i.rho = (rhoTail H pub b parsed).1
```

The actual row-31 query and row-32 rho entries now coincide with queryTail/rhoTail, including failed query results. The input theorem constructs the existing stored-decision input and proves its exact reader result, queryBytes decode, and rho equality; it does not replace the Classical choice with an assumed native representative. Fields and full Guard are now positive results against the corrected public parser. The earlier round-13 oversized-public negative results remain historical evidence only and are not imported or recompiled.

Hypotheses: D/E/pub/b/parsed/H/q are parameters; actual compact parse supplies row bounds and strict payload validity. Public parse success is the existing PublicEndpoint/public-domain obligation, passed explicitly (not inferred merely from absPublic or serializer success); pub.tag=2 is the existing S2 domain fact. The successful query result and legal query decode are intermediate tail hypotheses, to be discharged next from actual Prepared.new. Generic typedRows_take33 has no premises. No arithmetic EquationEndpoint, native RelationInputs or semantic-to-model value alignment is asserted here. All final audits list only propext, Classical.choice, Quot.sound. TailEntries attempt 1 removed an extra rfl after a closing rewrite; ReaderGuard attempt 1 corrected structure constructor layout; successful TailEntries 2 (0:04.76 / 4401060 KiB), ReaderGuard 2 (0:05.92 / 4437288 KiB), InputWitness 1 (0:05.60 / 4446772 KiB) all exit 0 and swap 0. Full evidence is in the compile JSON.

### Nineteenth compiled piece: actual Prepared.new tail

`lean/refine/AspisDigPreparedModelTail.lean:13` (successful-source-to-model tail refinement):

```lean
theorem prepared_model_tail
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (Contract_arrayMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix)
    (sem : r1_semantic.Verified Unit)
    (scratch g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (p : verifier.Prepared)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hsource : Parser.packedBufferedParsePath proof source)
    (hsem : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem))
    (h : verifier.Prepared.new (dig H) sem source.1 () scratch = .ok (.Ok p,g)) :
    let b := codecModelBytes proof
    let parsed := Parser.abstractPackedParsed proof source
    (queryTail H mpub b parsed).1 = .ok (p.queries.val.map UScalar.val) ∧
    CanonQM31 p.rho ∧
    absQM31 p.rho = SelectedChallengeMap.rhoOf (rhoTail H mpub b parsed).1 ∧
    ∃ q : Fin 22 → Fin 262144, LiteralQueryRead.decode (p.queries.val.map UScalar.val) = some q
```

The query result and rho used by the actual causal transcript are identified with the actual returned Prepared.new fields, in order. This discharges the successful-query and native decoder premises needed by the input/Guard composition; the earlier arbitrary-start tail theorem is no longer the endpoint. All native states and supplier equations are derived from the parser and successful producers. Hypotheses are the existing sliceArrayNe and arrayMap external contracts, exact checked public abstraction, actual packedBufferedParsePath, actual semantic success and actual Prepared.new success. No canonicality or model-data hypothesis remains. This is a tail/value refinement, not a complete emitted-query-log theorem, EquationEndpoint, or RelationInputs proof.

Attempt 1 required an explicit RHS type for the empty rho frame; attempt 2 passed exit 0, 0:03.97, RSS 4438284 KiB, swap 0. The audit has only permitted logical axioms and the pinned external constants already mapped in the Round-15 state/supplier entries above (AllocatorABICompilerSourceToELF + TrustedStd; CoreArraySliceOps HM-D; CoreOptionResultCombinators HM-C; Range.clone TrustedStd). The JSON retains the complete audit output and exact source identity/path. No new external contract is introduced.

### Twentieth compiled piece: DigFact_readers and exact Context query identity

`lean/refine/AspisDigFactReaders.lean:13` (successful-source-to-model reader refinement):

```lean
theorem DigFact_readers
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (Contract_arrayMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Oracle) (pub : Semantic.EmittedPublic) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (parsed : Parsed) (source : verifier.View × r1_wire.Prefix)
    (sem : r1_semantic.Verified Unit)
    (scratch g : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (p : verifier.Prepared)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hpublic : ∃ decoded, SemanticPublicWire.parsePublic mpub.pubBytes = some decoded)
    (hsource : Parser.packedBufferedParsePath proof source)
    (habs : Parser.abstractPackedParsed proof source = parsed)
    (hsem : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem))
    (h : verifier.Prepared.new (dig H) sem source.1 () scratch = .ok (.Ok p,g)) :
    let tr := transcript D E mpub (codecModelBytes proof) parsed H 40
    OraclePortAdmission.Guard (AspisOneTx.take33 tr) ∧ ∃ q i,
      queries (AspisOneTx.take33 tr) = some q ∧
      input parsed q (AspisOneTx.take33 tr) = some i ∧
      LiteralMatchingData.read ((typedRows parsed q tr).take 33) = some i.data ∧
      LiteralQueryRead.decode i.queryBytes = some q ∧
      LiteralQueryRead.decode (p.queries.val.map UScalar.val) = some q ∧
      CanonQM31 p.rho ∧ absQM31 p.rho = SelectedChallengeMap.rhoOf i.rho
```

`lean/refine/AspisDigContextQueries.lean:12` (successful-source-to-model reader refinement):

```lean
theorem context_prepared_source
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (h : Join.Context D X pub proof H mpub parsed p g q i) :
    ∃ source : verifier.View × r1_wire.Prefix, ∃ sem : r1_semantic.Verified Unit,
      Parser.packedBufferedParsePath proof source ∧
      Parser.abstractPackedParsed proof source = parsed ∧
      r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem) ∧
      verifier.Prepared.new (dig H) sem source.1 ()
        (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) = .ok (.Ok p,g)
```

`lean/refine/AspisDigContextQueries.lean:44` (successful-source-to-model reader refinement):

```lean
theorem DigFact_queryIdentity
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (h : Join.Context D X pub proof H mpub parsed p g q i) :
    LiteralQueryRead.decode (p.queries.val.map UScalar.val) = some q
```

DigFact_readers now supplies Guard and every reader/query/rho conjunct of SemEndpoint on its exact transcript and typedRows.take33 expressions. Native p.queries decode to the SAME q read from the causal transcript; legal decoding is not merely a separate existence result. EquationEndpoint and RelationInputs remain the arithmetic lane obligations, explicitly absent from this theorem rather than assumed in its fields. scratch is arbitrary, so the exact SemEndpoint zero scratch is an instance.

Hypotheses: the two existing external Prop contracts sliceArrayNe and arrayMap; checked absPublic; successful corrected public parsing (the existing PublicEndpoint obligation, owned separately); actual buffered source parse and its returned abstract Parsed identification; actual native semantic success and Prepared.new success. No causal-state equation, supplier equation, Fields/Guard, reader success, input existence, canonicality or native query identity is a premise. S2 tag follows the checked abstraction. The public-domain premise is retained explicitly because absPublic preserves arbitrary serializer bytes and does not itself assert validation; this is not a new claim that PublicEndpoint has been proved.

DigFact_queryIdentity has precisely the complete parameter list and Context conclusion of Merkle.DigFact_queryIdentity at 739706a995d: decode(p.queries)=some q. It needs no public-parse hypothesis: Context already supplies the causal query read, and native Prepared success determines its exact bytes. context_prepared_source is the successful-control-flow projection independently used by the Merkle lane, reproduced here under Messages to avoid adding its entire Merkle closure as a DIG dependency. It uses the existing model parse to discharge PackedCallerAdmitted and parser uniqueness, then extracts actual semantic/Prepared calls. No SemEndpoint is assumed. The read-only comparison against 739706a995d was local; attempts to fetch the lane branch found no remote ref and changed no source.

DigFact_readers attempt 1 passed exit 0, 0:04.60, RSS 4436264 KiB; ContextQueries attempt 1 passed exit 0, 0:03.88, RSS 4443896 KiB; swaps 0 throughout. Audits contain the permitted logical axioms plus only pinned emission externals already mapped above: TryReserveError/try_from/into_boxed_slice/try_reserve_exact (AllocatorABICompilerSourceToELF + TrustedStd), Slice eq/ne and Array.map (CoreArraySliceOps HM-D), unwrap_or_else and Option.eq (CoreOptionResultCombinators HM-C), Range.clone (TrustedStd). Exact command, target SHA, base revision, corrected LEAN_PATH, exit, wall, RSS, swap and complete audit output are retained in the compile JSON. Core requested Round-15 reader and Guard deliverables are now compiled; the additional lead-notes seven-field preparedAlignment request remains a separate next obligation. Status: target not yet established.

### Round 15 final audit and handoff

All 32 new DIG modules have successful capped receipts matching their final source SHA256. Existing dependencies were reused after the recorded corrected-environment recompiles; no package-wide or unchanged full regression ran. The final ContextQueries source changes only the local caller-admission variable name to hadmitted, avoiding any ambiguity with the prohibited tactic; attempt 2 passed (exit 0, wall 0:01.78, peak RSS 4443736 KiB, swaps 0) with unchanged theorem/audit. The complete receipt is in P0-DIG-R15-COMPILES.json. Static forbidden-proof-mechanism and file-size checks passed for new DIG sources. DIG-owned diff whitespace checks passed; the whole merged diff also contains pre-existing R-BIND log/diff whitespace, which was not edited. Host DIG footprint is 53 MiB (under 3 GiB). No memory/OOM kill or swap was used.

Established: actual causal alignment through row 30; strict matching-data reader on exactly SemEndpoint rows; actual input witness; DigFact_readers with native/model SAME-q decode, canonical native rho and exact rho identity; positive Fields/full Guard with the corrected public parser. Retained assumptions are the named slice-array inequality and array-map contracts, checked public abstraction, existing PublicEndpoint public-parse fact, and actual source parse/semantic/Prepared successes. These are reader/source refinements, not EquationEndpoint, RelationInputs or composed security.

The additional LEAD-NOTES consumer requirement DigFact_preparedAlignment remains open: canonical/aligned semantic alpha and circle coordinates, plus native alpha0/alpha1/kappa equals the same input data. Next deliverable is that seven-field theorem on exact Context, using the now-proved causal states and strict reader. PublicEndpoint serializer/validated-public parser compatibility is still owned separately and not claimed here. Status: target not yet established.

## Lead review of rounds 14-15 (zk-11, 16 November 2026)

Accepted, on the corrected objects.
- Causal-state alignment through row 30.
- The strict matching-data reader and input witness.
- DigFact_readers (AspisDigFactReaders.lean:13), with native and model query selection identical and rho aligned.
- The full Guard: Schedule (round 13) and Fields, the latter on the corrected public parse. Its public-parse premise is supplied by the landed public_endpoint.
- DigFact_queryIdentity in the exact Context form P1-MERKLE's hmerkle consumes (AspisMerkleHmerkle, landed). With it, the Merkle endpoint is discharged once composed.
Remaining for this lane: DigFact_preparedAlignment (the seven fields P2-WTS needs, exact shapes in the landed P2-WTS record), and the arithmetic EquationEndpoint / RelationInputs parts of SemEndpoint, shared with P2-SEM.
Status: target not yet established.

## Round 16 — exact prepared alignment and discharged endpoint wrappers

Merged `origin/future-version` at `c7b44e9e75163ade99ab68ea61b9f06a67b2239d` first; merge revision `baabcf0b331aff69a64f9f4e34faf6627db6e73d`. This includes the landed conditional Merkle and WTS families and the off-collision Stage2 composition. Read `/Users/dominic/ZK/AGENTS.md` completely, including security sections 1–8. No model, emitted Lean, Rust, Aeneas or library source was changed.

### Claims and before/after hypotheses

`AspisRefine.Messages.DigFact_preparedAlignment` in `lean/refine/AspisDigPreparedAlignment.lean:16` proves **the existing** `AspisRefine.Join.DigFact_preparedAlignment`, without redefining it. The complete seven-field definition is printed in the final audit receipt and the complete theorem statements (including all helper binders) are in [P0-DIG-R16-STATEMENTS.md](P0-DIG-R16-STATEMENTS.md). Its top statement is:

```lean
theorem DigFact_preparedAlignment
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse) :
    Join.DigFact_preparedAlignment
```

On every exact `Context D X pub proof H mpub parsed p g q i`, for every `v` successfully read from the exact `typedRows parsed q (AspisOneTx.take33 (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40))`, it supplies, in the landed consumer's order:

1. Canonicality of every returned `p.semantic_alpha` QM31.
2. Canonicality of both coordinates of every returned `p.z` circle point.
3. Embedded semantic-alpha equality with `SelectedOpeningFunctionals.alpha (v.semantic.map Prod.snd)`.
4. Embedded circle-coordinate equality with the same `v.circlePoints`.
5. Native alpha slot 0 equals `i.data.alpha0` after abstraction.
6. Native alpha slot 1 equals `i.data.alpha1` after abstraction.
7. Native kappa equals `i.data.kappa` after abstraction.

These are successful-source-to-model value refinements. The proof derives the native calls from Context, propagates the actual semantic round updates, uses the checked public initializer and parser-derived framed records, identifies the symbolic record states with the causal transcript states, and projects the successful strict readers. It does not assume any alpha/circle/data equality, canonicality, endpoint conclusion, or semantic arithmetic conclusion. The scratch array is the exact zero scratch in Context. Native calls elsewhere in the helper lemmas allow arbitrary scratch.

`AspisRefine.Messages.hmerkle`, `lean/refine/AspisDigHmerkle.lean:9`:

```lean
theorem hmerkle
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8) :
    ∀ D X pub proof H mpub parsed p g q i,
      Join.Context D X pub proof H mpub parsed p g q i →
      Join.MerkleEndpoint pub proof H p parsed q
```

Before: landed `Merkle.hmerkle` also required `Merkle.DigFact_queryIdentity`. After: the existing Round-15 `Messages.DigFact_queryIdentity ContractNe ContractMap` instantiates that premise. Quantifiers, exact Context, native queries, and endpoint conclusion are unchanged. Only the three landed external behaviour contracts remain; no query-identity premise is repackaged.

`AspisRefine.Messages.hweights`, `lean/refine/AspisDigHweights.lean:8`:

```lean
theorem hweights
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : AspisR1.LiteralByteProtocol.Decoder) (X : AspisR1.LiteralByteProtocol.Extractor)
    (geom : GeomFact_equalityTables) :
    ∀ pub proof H mpub parsed p g q i,
      Join.Context D X pub proof H mpub parsed p g q i → Join.WeightsEndpoint p i.data
```

Before: landed `Join.hweights D X` required both `Join.DigFact_preparedAlignment` and `GeomFact_equalityTables`. After: the alignment premise is discharged by the theorem above. The same geometry fact remains explicit, with its definition printed in the final audit; it concerns canonicality and values of the actual equality/digit tables, not a Weights endpoint conclusion. This is exactly the guarded weights family used by `AspisStage2TransportOC`. No off-collision composition or numerical security claim is newly asserted here.

### Helper classifications and all hypotheses

Every complete statement and file:line is recorded in the statement companion; the final audit also checks their elaborated types.

| Declarations | Classification and premises |
| --- | --- |
| `semantic_success_value`, `semantic_round_values`, `semantic_rounds_values` | Local successful-source sample/update refinements. Only the specified successful emitted call; arbitrary native input state and arithmetic inputs. Source checks remain in the antecedent. |
| `circle_row_value`, `verify_finish_values` | Local successful-source sample refinements. Existing unwrapOrElse contract and successful actual circle/finish call; the row-specific circle sampler is the existing model sampler. |
| `recordBlock_fold`, `begin_round_prefix`, `begin_rounds`, `begin_rounds_first` | Symbolic representation/schedule lemmas. Only `n ≤ 27` for the fold lemma, and finite indices for the list identities. They are not source-refinement or endpoint theorems. |
| `verified_values` | Successful-source values at indexed record states. Existing unwrapOrElse contract, checked `absPublic`, and actual semantic verifier success. No public-parse or matching-data assumption. |
| `readRows_challenge` | Model transcript/reader projection. Existing parser row bounds and `0 < i < 31`, not any native value premise. |
| `recordChallenge_causal` | Symbolic model/state correspondence. Existing exact model packed-parser success and `1 ≤ n ≤ 26`. |
| `packed_semantic_values` | Successful-source-to-causal values. Existing sliceArrayNe and unwrapOrElse contracts; checked public abstraction; actual packed buffered parse path and actual semantic verifier success. |
| `scalar_ordinary_success_value`, `prepared_end_scalars`, `prepared_new_scalar_fields` | Local successful-source projections. Actual successful native call; ordinary scalar also needs the named source row bound `< 96`. No model-data equality. |
| `prepared_samples_causal_values` | Successful-source-to-causal values. Existing sliceArrayNe contract, checked public abstraction, actual packed parse path, actual semantic success and Prepared sampler success. |
| `semantic_read_challenge`, `opening_view_values`, `matching_read_scalars` | Model-reader projection lemmas, conditional only on successful existing strict readers and, for the first, the indexed ordinary challenge read. They assert no native correspondence. |
| `DigFact_preparedAlignment`, `hmerkle`, `hweights` | Exact Context-guarded source-to-model family refinements as stated above. Only named landed external contracts and, for hweights, the authorized GEOM implementation fact remain. |

All source-success and parser/public premises in the helpers are the actual calls/preconditions in the brief; the final guarded families obtain them from Context. No new structure, class, axiom, or hypothesis field carries a requested conclusion. No PlatformWord64 hypothesis is used. The semantic-round U8 cast/add uses the existing width-generic `semantic_round_row`; the opening proof uses the existing bounded row, fold-count and payload-concatenation lemmas. State recurrences remain symbolic; only small schedules and arrays of at most ten slots are normalized.

### Corrected environment, resources and validation

`bash W/p0/env/check_env.sh` passed at the start: all four raw emission Funs/Types SHA256 values matched the brief. The verifier LEAN_PATH is `W/p0/dig/objs : W/p0/bind/objs : W/p0/{acc,abs,codec,parse,sem,wts,merkle,geom}/objs :` the remaining corrected `lean_path_verifier_bind.txt` entries (`env`, `x6`, pinned verifier native objects, Aeneas/Mathlib). The complete expanded path is retained with **every attempt** in [P0-DIG-R16-COMPILES.json](P0-DIG-R16-COMPILES.json), including argv, source SHA256, source revision and full receipt files. Pool objects are absent.

All 37 attempts ran through `FV_CAP_G=8 bash W/fv_slot.sh <unique-attempt> 180 env LEAN_PATH=… lean -j1 -M7000 -DElab.async=false -o <module>.olean.new <module>.lean`, one scope at a time. Each launch checked `W/p0/HOLD`; it was absent. Receipts include admission reservations and explicit MemoryHigh/MemoryMax/MemorySwapMax. Writes stayed under `W/p0/dig`; replaced objects moved to quarantine. The missing `CoreIteratorAny_chunksExactU8` contract object was added to the existing DIG contracts overlay by symlink to the accepted Merkle object, without copying an object tree.

Smallest helpers were compiled before their dependent value/reader and endpoint modules. The final `AspisDigRound16Audit` imports both completed wrapper closures and checks all 23 new theorem types and axioms. It is a focused combined import/audit, not a package-wide release replay. Existing accepted corrected-environment dependencies were reused: Round-15 DIG, landed Merkle Round-7 and WTS Round-7 receipts/closure audits. [P0-DIG-R16-DEPENDENCIES.json](P0-DIG-R16-DEPENDENCIES.json) records the resolved object path/hash and matching host source for all 358 refinement modules in the recursive source import closure. No object or matching source is missing. This source/object identity inventory does not itself replace the earlier compile evidence.

Final successful receipts (all exit 0; RSS in KiB; swap column is the recorded swap count):

| Target | Attempt | Wall | Peak RSS | Swap |
| --- | --- | --- | --- | --- |
| AspisDigCausalChallenges | DIG16-AspisDigCausalChallenges-2 | 0:01.77 | 4445280 | 0 |
| AspisDigCircleValues | DIG16-AspisDigCircleValues-1 | 0:01.90 | 4425948 | 0 |
| AspisDigHmerkle | DIG16-AspisDigHmerkle-2 | 0:01.80 | 4448240 | 0 |
| AspisDigHweights | DIG16-AspisDigHweights-2 | 0:01.85 | 4462080 | 0 |
| AspisDigMatchingValues | DIG16-AspisDigMatchingValues-1 | 0:02.39 | 4472784 | 0 |
| AspisDigOpeningSampleValues | DIG16-AspisDigOpeningSampleValues-1 | 0:01.69 | 4441912 | 0 |
| AspisDigOpeningViewValues | DIG16-AspisDigOpeningViewValues-4 | 0:02.43 | 4474368 | 0 |
| AspisDigPackedValues | DIG16-AspisDigPackedValues-2 | 0:01.90 | 4450468 | 0 |
| AspisDigPreparedAlignment | DIG16-AspisDigPreparedAlignment-1 | 0:03.90 | 4496344 | 0 |
| AspisDigPreparedScalarFields | DIG16-AspisDigPreparedScalarFields-1 | 0:01.66 | 4444464 | 0 |
| AspisDigPreparedScalarValues | DIG16-AspisDigPreparedScalarValues-1 | 0:02.21 | 4454200 | 0 |
| AspisDigRecordValues | DIG16-AspisDigRecordValues-1 | 0:01.81 | 4426264 | 0 |
| AspisDigRound16Audit | DIG16-AspisDigRound16Audit-2 | 0:01.73 | 4475212 | 0 |
| AspisDigSemanticFinishValues | DIG16-AspisDigSemanticFinishValues-2 | 0:03.44 | 4458852 | 0 |
| AspisDigSemanticRoundValues | DIG16-AspisDigSemanticRoundValues-2 | 0:01.87 | 4423464 | 0 |
| AspisDigSemanticRoundsValues | DIG16-AspisDigSemanticRoundsValues-4 | 0:05.01 | 4528012 | 0 |
| AspisDigSemanticSampleValues | DIG16-AspisDigSemanticSampleValues-5 | 0:01.59 | 4422860 | 0 |
| AspisDigVerifiedValues | DIG16-AspisDigVerifiedValues-3 | 0:02.20 | 4429276 | 0 |

The final audit passed on attempt 2 after removing an unavailable pretty-printer option (`pp.width`); no theorem statement changed. Other failed attempts are retained in the compile JSON: missing contract overlay entry, byte-map rewrite syntax/representation alignment, tiny list normalization, missing namespace/explicit finite bounds, strict-reader dependent-match projections, and the initially overqualified geometry-fact name. A dependent import was attempted before its predecessor had passed and immediately failed to find that object; it performed no replay. These were elaboration/environment failures, not mathematical counterexamples or memory failures. There was no memory/OOM kill and no swap. The final maximum reported RSS was 4,528,012 KiB. All 18 final source SHA256 values match successful receipts; the forbidden-proof-mechanism and file-size scans passed, as recorded in [P0-DIG-R16-FINAL.json](P0-DIG-R16-FINAL.json).

### Axioms and trust rows

The complete final audit output is in the final audit receipt; [P0-DIG-R16-AXIOMS.json](P0-DIG-R16-AXIOMS.json) contains each theorem's exact list and the pinned external declaration file/line. Only `propext`, `Classical.choice`, `Quot.sound` and the following pinned externals appear. Their declarations were checked against `verifier/native/src/AspisX1/{TypesExternal,FunsExternal}.lean`; external registry hashes are recorded. No sorryAx, ofReduceBool or non-emission axiom appears in the final successful audit.

| External constant | Trust row in ASPIS-VERIFIER-TRUST-MAP-d634ff96a62.tsv (research 3dbb6b35d88) |
| --- | --- |
| `alloc.collections.TryReserveError` | AllocatorABICompilerSourceToELF + TrustedStd |
| `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from` | AllocatorABICompilerSourceToELF + TrustedStd |
| `alloc.vec.Vec.into_boxed_slice` | AllocatorABICompilerSourceToELF + TrustedStd |
| `alloc.vec.Vec.try_reserve_exact` | AllocatorABICompilerSourceToELF + TrustedStd |
| `Slice.Insts.CoreCmpPartialEqArray.eq` | CoreArraySliceOps (HM-D) |
| `Slice.Insts.CoreCmpPartialEqArray.ne` | CoreArraySliceOps (HM-D) |
| `core.array.Array.map` | CoreArraySliceOps (HM-D) |
| `core.result.Result.unwrap_or_else` | CoreOptionResultCombinators (HM-C) |
| `core.option.Option.Insts.CoreCmpPartialEqOption.eq` | CoreOptionResultCombinators (HM-C) |
| `core.iter.traits.iterator.Iterator.any.default` | CoreIteratorAny (hmerkle only) |
| `core.ops.range.Range.Insts.CoreCloneClone.clone` | TrustedStd |

Behaviour is used only through the existing named Prop contracts where needed. In particular circle fallback uses the landed standard Result unwrapOrElse contract; Merkle's iterator behaviour uses its landed chunksExactU8 contract. The other opaque constants remain visible in successful-source terms at the existing external trust boundary. No new external contract is declared. These ideal-oracle `dig H` statements do not assert a deployed SHA-256 realization; the existing separate runtime contract is unchanged.

### Handoff

Established: the exact seven-field `DigFact_preparedAlignment`; Context-guarded `hmerkle` with only the landed external contracts; Context-guarded `hweights` with only `GeomFact_equalityTables` plus existing external contracts. Quantifiers and conclusions match the landed consumers. No model weakening, additional canonicality premise or hidden implementation-alignment premise was introduced.

Validation: focused successful compiles of all 18 final modules, a combined 23-theorem statement/axioms audit, exact-source/receipt matching, and reused corrected predecessor evidence. The host DIG footprint is 66 MiB, below the 3 GiB limit. No unchanged package-wide regression ran. Remaining blockers: GEOM equality-table fact for weights, semantic EquationEndpoint/RelationInputs and the other open composed soundness obligations. Next deliverable for DIG/SEM is source arithmetic-to-model EquationEndpoint and RelationInputs on the same exact causal data. Status: target not yet established.

## Lead review of round 16 (zk-11, 16 November 2026)

Accepted.
- DigFact_preparedAlignment is proved in the exact seven-field shape P2-WTS's hweights consumes.
- hmerkle's query-identity premise is discharged, leaving only the landed external contracts, so the MERKLE endpoint is closed.
- hweights's alignment premise is discharged, leaving GeomFact_equalityTables (P1-GEOM) and the external contracts.
review_landing.py at 1f6e410c590: 18/18 clean, all bind-first; no unsound constructs; no raised limits; no sorryAx on any clean compile; the record append removes nothing.
Next: the semantic EquationEndpoint / RelationInputs arithmetic, shared with P2-SEM.
Status: target not yet established.


## Round 17 — RelationInputs for SemEndpoint (16 November 2026)

Merged `origin/future-version` first, fast-forwarding the clean lane from `ff3ab7ce1c3` to `1360593d790`. The source revision in every Round-17 compile receipt is `1360593d790` plus the recorded module SHA256. Read `W/p0/dig/LEAD-NOTES.md`, including **SPLIT OF SemEndpoint WORK**, and the complete repository AGENTS.md. The split is unchanged: DIG establishes RelationInputs and rho; P2-SEM owns EquationEndpoint, carried semantic fields and hsem assembly.

### Exact result and hypotheses

`AspisRefine.Messages.DigFact_relationInputs` is proved in [AspisDigRelationInputs.lean](../lean/refine/AspisDigRelationInputs.lean:14):

```lean
theorem DigFact_relationInputs
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i) :
    Join.RelationInputs proof p i.data ∧ CanonQM31 p.rho ∧
      absQM31 p.rho = SelectedChallengeMap.rhoOf i.rho
```

`Join.RelationInputs` is the unchanged definition in AspisJoinInterface, expanded in [P0-DIG-R17-STATEMENTS.txt](P0-DIG-R17-STATEMENTS.txt). For **every** successful `relation_view` v and both actual alpha array reads a0/a1, it provides c0/c1 with `Relation.Coefficients v.round0 c0` and `Relation.Coefficients v.round1 c1`; `CanonE a0`, `CanonE a1`, `CanonE p.claim`; `i.data.p0/p1 = OpeningPolynomialView.polynomial c0/c1`; `i.data.alpha0/alpha1 = absE a0/a1`; and `absE p.claim = JointFunctionalBinding.claimedValue i.data.Y i.data.c0 i.data.gamma i.data.kappa`. The remaining conjuncts are exactly `CanonQM31 p.rho` and `absQM31 p.rho = SelectedChallengeMap.rhoOf i.rho`.

The only hypotheses beyond unchanged Context are:

- `ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe`: the existing library inequality contract needed by the packed parse/source cut.
- `ContractMap : AspisContracts.CoreArraySliceOps.arrayMap`: the existing library map contract needed by the native query/rho producer refinement.
- `ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse`: the existing library Result fallback contract used by landed preparedAlignment/circle sampling.
- `ctx : Join.Context ...`: checked public abstraction, actual model compact parse, actual emitted prepare_packed success, and the actual query/input reader equations, exactly as already authorized by the lead. Its full definition is printed in the statement artifact. It contains no relation arithmetic or canonicality conclusion.

D/X, the total oracle H, native/model public values, proof, parsed, prepared p, scratch result g, q and i are universally quantified data. No PublicPre, additional public-parse premise, PlatformWord64, sampler-value hypothesis, CanonSem hypothesis or relation-input assumption is added to the final statement. All helper premises below are derived at their final call sites. No new contract, axiom, structure or class is introduced.

### Construction and scope

The strict MatchingData reader exposes its actual row-25/26 circle payloads, row-27 low sequence, row-28 inactive value and row-29/30 coefficients. Successful semantic verification exposes the exact claims/extra/before-Z1 decoders. The source `claims` routine overwrites all three heap-backed blocks; the proof does not assume allocation seed values. A bounded symbolic invariant refines `validated_values_loop`, including all wrapping index arithmetic; counts are at most 116, so its largest byte window is 3712 bytes. `decode_k_low` proves all 29 returned values canonical and equal to the relevant strict payload window. These facts prove CanonSem and identify the six claimY vectors with the unchanged `SelectedOpeningClaims.Y`.

P1-ACC's `prepared_finish_refines` / `prepared_claim_refines` supply claim arithmetic for the actual Prepared.new result. All sampler canonicality comes from its landed `SamplerFact_*` theorems. The new gamma projection aligns row 27 with the existing model gamma sampler; landed `DigFact_preparedAlignment` supplies alpha0/alpha1/kappa alignment. Codec encoding identities identify the two relation polynomials, including dropping exactly the second payload's 32-byte root. The existing prepared_model_tail and actual input row 32 identify rho. This is the rho slice of the landed DigFact_readers argument on Context; it avoids adding the low-level readers theorem's public-decoding premise.

The result is an ideal-oracle successful-source-to-model refinement for the pinned packed two-fold path. It does not establish EquationEndpoint, relation boundary checks, final acceptance, deployed SHA-256 realization or the security target. The unchanged P1-ACC finish_relation_round results remain available to P2-SEM/acceptance consumers once these inputs are supplied; no boundary/evaluation conclusion is included in this lane's result.

### Complete theorem inventory

Every theorem's full elaborated statement and exact `#print axioms` output is retained in [P0-DIG-R17-STATEMENTS.txt](P0-DIG-R17-STATEMENTS.txt), generated by the committed [AspisDigRound17Audit.lean](../lean/refine/AspisDigRound17Audit.lean). Each entry below identifies its source and all hypothesis categories, classification, and scope. The final JSON also records each declaration's precise source line.

| Theorem and source | Classification, hypotheses and established scope |
| --- | --- |
| `circle_low_sequence` — [AspisDigCircleClaims.lean:14](../lean/refine/AspisDigCircleClaims.lean:14) | Model codec/source byte representation. Strict circle decode only; supplies exact frame length and strict low sequence after the five-byte header. |
| `semantic_claims_values` — [AspisDigCircleClaims.lean:31](../lean/refine/AspisDigCircleClaims.lean:31) | Successful-source-to-codec refinement. Actual verify_unobserved success; under strict decodes of the returned prefix circle records, proves CanonSem and all claim/extra/before-Z1 values. Its conditional record-decode premises are discharged from the Context reader in DigFact_relationInputs. |
| `claims_decode_fields` — [AspisDigClaimsFields.lean:11](../lean/refine/AspisDigClaimsFields.lean:11) | Local successful-source control-flow projection. Actual claims success only; proves all three returned claim blocks are the reached decode_k outputs, independently of allocation seed contents. |
| `low_sequence_window` — [AspisDigDecodeK.lean:12](../lean/refine/AspisDigDecodeK.lean:12) | Model codec identity. Strict sequence decode and off+count ≤ n; preserves the selected ordered window. |
| `checked_mul_small` — [AspisDigDecodeK.lean:27](../lean/refine/AspisDigDecodeK.lean:27) | Width-generic library arithmetic helper. Product ≤ 65535; establishes checked multiplication success and exact value. |
| `checked_add_small` — [AspisDigDecodeK.lean:38](../lean/refine/AspisDigDecodeK.lean:38) | Width-generic library arithmetic helper. Sum ≤ 65535; establishes checked addition success and exact value. |
| `decode_k_low` — [AspisDigDecodeK.lean:49](../lean/refine/AspisDigDecodeK.lean:49) | Local emitted-record refinement. Count ≤ 116, exact framed length, strict low-sequence payload, off+29 ≤ count and successful native decode_k; proves canonical values of the 29-entry output. The final theorem derives all these caller-domain premises. |
| `prepared_new_claim_value` — [AspisDigPreparedClaimValue.lean:11](../lean/refine/AspisDigPreparedClaimValue.lean:11) | Local source-to-model arithmetic composition. CanonSem, strict Y1 cell decodes and sufficient length, canonical inactive value, actual Prepared.new success. Uses P1-ACC prepared_finish_refines and discharges all five sampler canonicality conditions internally; proves the actual returned claim. Its caller-domain premises are discharged in DigFact_relationInputs. |
| `scalar_gamma_success_value` — [AspisDigPreparedGammaValues.lean:12](../lean/refine/AspisDigPreparedGammaValues.lean:12) | Local successful-source sampler refinement. Actual gamma scalar success and row < 96; exact existing modulo-field gamma sampler at the absorbed causal block. |
| `prepared_end_gamma` — [AspisDigPreparedGammaValues.lean:23](../lean/refine/AspisDigPreparedGammaValues.lean:23) | Local successful-source projection. Actual preparedSampleEnd success only; retains its supplied gamma. |
| `prepared_samples_causal_gamma_values` — [AspisDigPreparedGammaValues.lean:41](../lean/refine/AspisDigPreparedGammaValues.lean:41) | Successful-source-to-causal sampler refinement. Existing sliceArrayNe contract, checked public abstraction, actual packed path, actual semantic success and actual Prepared sampler success. Proves gamma/kappa/alpha values at causal blocks; assumes no model-field identity. |
| `readRows_decode` — [AspisDigRelationBytes.lean:10](../lean/refine/AspisDigRelationBytes.lean:10) | Model reader/byte projection. Actual model compact parse, row 0 < j < 33; equates readAt to decoding that actual row, without assuming readAt success. |
| `framed_injective` — [AspisDigRelationBytes.lean:26](../lean/refine/AspisDigRelationBytes.lean:26) | Model framing identity. Equal tagless length frames imply equal payloads. |
| `opening_payload_bytes` — [AspisDigRelationBytes.lean:31](../lean/refine/AspisDigRelationBytes.lean:31) | Model codec identity. Successful strict opening frame decode; recovers the exact encoded payload bytes. |
| `coefficients_of_encoding` — [AspisDigRelationBytes.lean:39](../lean/refine/AspisDigRelationBytes.lean:39) | Local byte/codec helper. Native bytes equal the existing wide-sequence encoding; derives Relation.Coefficients with every cell decode. |
| `relation_view_bytes` — [AspisDigRelationBytes.lean:51](../lean/refine/AspisDigRelationBytes.lean:51) | Local successful-source projection. Exact packed wire length and actual relation_view success; identifies its two coefficient slices at the pinned offsets. |
| `DigFact_relationInputs` — [AspisDigRelationInputs.lean:14](../lean/refine/AspisDigRelationInputs.lean:14) | Exact Context-guarded source-to-model refinement. Only the three existing external contracts and unchanged Context. Establishes the requested RelationInputs conjunct and rho canonicality/alignment; does not prove EquationEndpoint, relation boundaries or whole-verifier soundness. |
| `low_decode_wide` — [AspisDigRelationModelValues.lean:14](../lean/refine/AspisDigRelationModelValues.lean:14) | Model codec implication. Strict low decode implies the existing wide decode of the same value. |
| `low_sequence_wide` — [AspisDigRelationModelValues.lean:23](../lean/refine/AspisDigRelationModelValues.lean:23) | Model codec implication. Strict low sequence implies the existing pointwise wide sequence. |
| `low_embed` — [AspisDigRelationModelValues.lean:31](../lean/refine/AspisDigRelationModelValues.lean:31) | Model algebra identity. For any LowWide subtype value, embedding its lower coordinate reconstructs the value; uses only its defining zero-upper-coordinate property. |
| `claimY_selected` — [AspisDigRelationModelValues.lean:35](../lean/refine/AspisDigRelationModelValues.lean:35) | Model/source-value algebra join. Pointwise claim/extra/before-Z1 identities only; equates the P1-ACC claimY function with the existing selected six-vector Y. These equalities are derived from semantic_claims_values at the final call. |
| `context_rho` — [AspisDigRelationModelValues.lean:50](../lean/refine/AspisDigRelationModelValues.lean:50) | Exact Context-guarded source-to-model refinement. Existing sliceArrayNe and arrayMap contracts plus unchanged Context; derives canonical p.rho and its identity with i.rho from the actual row-32 field, without a new public-admission premise. |
| `matching_relation_payloads` — [AspisDigRelationRead.lean:9](../lean/refine/AspisDigRelationRead.lean:9) | Model-reader projection. Successful LiteralMatchingData.read only; exposes the strict payloads and existing data fields, with no source equality premise. |
| `verify_finish_claim_fields` — [AspisDigSemanticClaimFields.lean:9](../lean/refine/AspisDigSemanticClaimFields.lean:9) | Local successful-source control-flow projection. Actual verify_finish_unobserved success only; retains the reached claims/extra/before-Z1 decoders and returned field identities. |
| `validated_cell_native` — [AspisDigValidatedCell.lean:17](../lean/refine/AspisDigValidatedCell.lean:17) | Local source/codec helper. Exactly 32 bytes and successful emitted wide decoder; identifies the four unchecked low-limb reads with its lower coordinate. |
| `validated_cell_low` — [AspisDigValidatedCell.lean:45](../lean/refine/AspisDigValidatedCell.lean:45) | Local source-to-codec refinement. Strict low decoder success supplies canonicality and the low-field embedding identity. |
| `validated_values_loop_refines` — [AspisDigValidatedValues.lean:9](../lean/refine/AspisDigValidatedValues.lean:9) | Local emitted-loop refinement. N ≤ 116, sufficient byte length, pointwise cell returns, bounded remaining count and the processed-prefix invariant; proves the whole returned array. These generic invariant premises are discharged by validated_values_low. |
| `validated_values_low` — [AspisDigValidatedValues.lean:79](../lean/refine/AspisDigValidatedValues.lean:79) | Local source-to-codec refinement. N ≤ 116 and strict low-sequence decoding; derives cell returns, canonicality and each output value internally. |
| `verified_finish_source` — [AspisDigVerifiedClaimSource.lean:8](../lean/refine/AspisDigVerifiedClaimSource.lean:8) | Local successful-source control-flow projection. Actual verify_unobserved success only; exposes its real Prefix.parse and finish calls. |

### Corrected environment and validation

`bash W/p0/env/check_env.sh` passed at the start, matching all four pinned verifier/Pool Funs/Types SHA256 values. The verifier environment is `W/p0/dig/objs : W/p0/bind/objs : W/p0/{acc,abs,codec,parse,sem,wts,merkle,geom}/objs :` the remaining entries of `lean_path_verifier_bind.txt`. Bind objects precede env/x6. The complete expanded LEAN_PATH appears in **every** [P0-DIG-R17-COMPILES.json](P0-DIG-R17-COMPILES.json) attempt, with command argv, source hash/revision, exit, wall, RSS, swap, admission and cgroup receipts. Pool objects are absent.

All 41 attempts used a unique `DIG17-*` receipt through `FV_CAP_G=8 bash W/fv_slot.sh <attempt> 180 env LEAN_PATH=... /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 -M7000 -DElab.async=false -o W/p0/dig/objs/<module>.olean.new W/p0/dig/src/<module>.lean`. The runner checked HOLD before every launch; no HOLD wait occurred. Only one DIG scope ran at once; each had MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax=0, under fv_slot admission reservations. Successful objects were promoted by rename; replaced objects were retained in lane quarantine.

Source-upload deviation: iterative source replacements used direct scp instead of the requested write-new-and-rename protocol. Before handoff all 14 final source files were resealed by writing new files, moving the existing files into lane quarantine and renaming the new files into place. SHA256 equality with the successful compile receipts was confirmed. No object tree was copied and no file was deleted. This reseal changed no source bytes and did not trigger an unchanged regression.

The smallest changed generic modules were compiled first, then their dependent source/claim/reader joins, then DigFact_relationInputs, then one combined 29-theorem statement/axioms audit. The 27 unsuccessful attempts were elaboration/proof-representation issues (if/bind normal forms, scalar-width definitional transparency, finite indices, dependent payload pairs and array/reader projections). Their exact diagnostics remain in the compile artifact; they are not passing evidence. There was no memory/OOM kill, increased limit, swap or mathematical counterexample. The largest final RSS was 4,504,028 KiB. No package-wide replay or unchanged full regression ran.

Final focused successes (all exit 0; swap 0):

| Target | Receipt | Wall | Peak RSS (KiB) |
| --- | --- | --- | --- |
| AspisDigCircleClaims | DIG17-AspisDigCircleClaims-3 | 0:01.95 | 4483912 |
| AspisDigClaimsFields | DIG17-AspisDigClaimsFields-3 | 0:02.29 | 4484304 |
| AspisDigDecodeK | DIG17-AspisDigDecodeK-4 | 0:02.44 | 4492600 |
| AspisDigPreparedClaimValue | DIG17-AspisDigPreparedClaimValue-2 | 0:01.69 | 4451012 |
| AspisDigPreparedGammaValues | DIG17-AspisDigPreparedGammaValues-1 | 0:01.95 | 4459192 |
| AspisDigRelationBytes | DIG17-AspisDigRelationBytes-2 | 0:01.78 | 4473520 |
| AspisDigRelationInputs | DIG17-AspisDigRelationInputs-2 | 0:02.50 | 4490828 |
| AspisDigRelationModelValues | DIG17-AspisDigRelationModelValues-2 | 0:02.06 | 4486568 |
| AspisDigRelationRead | DIG17-AspisDigRelationRead-1 | 0:02.18 | 4478524 |
| AspisDigRound17Audit | DIG17-AspisDigRound17Audit-1 | 0:01.75 | 4464960 |
| AspisDigSemanticClaimFields | DIG17-AspisDigSemanticClaimFields-1 | 0:02.83 | 4498520 |
| AspisDigValidatedCell | DIG17-AspisDigValidatedCell-10 | 0:06.33 | 4504028 |
| AspisDigValidatedValues | DIG17-AspisDigValidatedValues-8 | 0:02.25 | 4486448 |
| AspisDigVerifiedClaimSource | DIG17-AspisDigVerifiedClaimSource-1 | 0:01.70 | 4470896 |

[P0-DIG-R17-FINAL.json](P0-DIG-R17-FINAL.json) confirms every final local source hash matches a successful receipt, all 14 modules are present, all 29 declarations were audited, and forbidden Lean mechanisms/file-size checks passed. [P0-DIG-R17-DEPENDENCIES.json](P0-DIG-R17-DEPENDENCIES.json) inventories all 301 refinement modules in the recursive final audit closure: every resolved object exists and every local source hash has a matching host source. This is an identity inventory, not a replacement for predecessor compile evidence. Reused corrected-environment evidence is the accepted DIG Round-15/16 closure and P1-ACC Round-6/landed CODEC/PARSER/WTS predecessors. No model, Rust, emission or library file was edited. The DIG host footprint is approximately 72 MiB, well below 3 GiB.

### Axioms and trust rows

[P0-DIG-R17-AXIOMS.json](P0-DIG-R17-AXIOMS.json) retains each theorem's exact audit list and the external registry mapping. Every final list contains only `propext`, `Classical.choice`, `Quot.sound` and the following pinned external constants. The verifier native TypesExternal/FunsExternal SHA256 values were rechecked and equal the accepted Round-16 registry hashes. No sorryAx, ofReduceBool or non-emission axiom occurs in any final theorem. Failed compile diagnostics containing sorryAx are retained as failures only.

| External constant | Trust row; pinned declaration |
| --- | --- |
| `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from` | AllocatorABICompilerSourceToELF + TrustedStd; FunsExternal.lean:191 |
| `Slice.Insts.CoreCmpPartialEqArray.eq` | CoreArraySliceOps (HM-D); FunsExternal.lean:39 |
| `Slice.Insts.CoreCmpPartialEqArray.ne` | CoreArraySliceOps (HM-D); FunsExternal.lean:29 |
| `alloc.collections.TryReserveError` | AllocatorABICompilerSourceToELF + TrustedStd; TypesExternal.lean:48 |
| `alloc.vec.Vec.into_boxed_slice` | AllocatorABICompilerSourceToELF + TrustedStd; FunsExternal.lean:210 |
| `alloc.vec.Vec.try_reserve_exact` | AllocatorABICompilerSourceToELF + TrustedStd; FunsExternal.lean:200 |
| `core.array.Array.map` | CoreArraySliceOps (HM-D); FunsExternal.lean:60 |
| `core.ops.range.Range.Insts.CoreCloneClone.clone` | TrustedStd; FunsExternal.lean:99 |
| `core.option.Option.Insts.CoreCmpPartialEqOption.eq` | CoreOptionResultCombinators (HM-C); FunsExternal.lean:118 |
| `core.result.Result.unwrap_or_else` | CoreOptionResultCombinators (HM-C); FunsExternal.lean:127 |

Trust mapping is the same verifier map of record, `ASPIS-VERIFIER-TRUST-MAP-d634ff96a62.tsv` (research `3dbb6b35d88`), and its accepted Round-16 mapping. Behavioural use of inequality, array mapping and fallback goes through the three existing named Prop contracts. The other opaque constants occur at the actual successful-source trust boundary; allocation contents are not inferred from an opaque external. No new runtime digest assumption is introduced by this ideal-oracle theorem.

### Handoff

Established: `AspisRefine.Messages.DigFact_relationInputs` on unchanged exact Context, including both Relation.Coefficients parses, canonical a0/a1/p.claim, both model polynomial identities, both alpha identities, the model claimedValue identity, and canonical/aligned rho. Only existing sliceArrayNe, arrayMap and unwrapOrElse library contracts remain; no arithmetic or reader-alignment hypothesis is retained.

Validation: 14 final focused module compiles including one combined statement/axioms audit, exact local/host source hash matching, and a 301-module dependency identity inventory. Corrected predecessor compile evidence was reused; no full frozen-manifest/security replay ran. Remaining blocker: P2-SEM's EquationEndpoint/carried semantic fields and hsem assembly, followed by the other open composed soundness obligations. Next deliverable: instantiate this theorem in the Context-scoped semantic endpoint using the already landed readers/Guard. Status: target not yet established.

## Lead review of round 17 (zk-11, 16 November 2026)

Accepted. DigFact_relationInputs (AspisDigRelationInputs.lean:14): on the exact Context, the full RelationInputs conjunct of SemEndpoint, plus CanonQM31 p.rho and its alignment with rhoOf i.rho. Only sliceArrayNe, arrayMap and unwrapOrElse remain. review_landing.py at 9a8c13ca75d: 14/14 clean and bind-first; no unsound constructs; no raised limits; the record append removes nothing.
P0-DIG's share of SemEndpoint is complete: DigFact_readers, the full Guard and DigFact_relationInputs. P2-SEM assembles hsem with EquationEndpoint and the carried fields.
Status: target not yet established.
