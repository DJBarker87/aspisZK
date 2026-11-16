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
