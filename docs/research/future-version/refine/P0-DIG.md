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
