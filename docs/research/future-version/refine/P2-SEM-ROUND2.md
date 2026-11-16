# Round 2

Lane P2-SEM; base a970c89ec7386b78e58d66826c73e2b4c341b6da.
Binding lead ruling retained: public parse join STOPPED; model, absPublic,
decodeAfter and finding modules unchanged. No keys created or destroyed.
Read /Users/dominic/ZK/AGENTS.md completely, Round 1 and inventory. Environment
check passed all four pinned source hashes before use. No HOLD before launches.
Reuse: pinned model/emission/environment objects and the hash-checked Round 1
ABS cache by reference. One capped module at a time; no full manifest replay.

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
