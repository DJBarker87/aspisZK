# P2-SEM round 3

Merged origin/future-version first (merge 9ea history: exact revision in compile
receipts). Read /Users/dominic/ZK/AGENTS.md completely. Pinned environment
check passed all four emission hashes. No Rust, emitted source, model, library,
keys or toolchain changed. Public parse join remains with R-BIND; decoded
public statement is the intended input of the future semantic join.

## Concrete mask tower basis

AspisSemanticMaskBasis.lean establishes two CM31 source helpers and the actual
mul_tower_basis dispatch, including panic for every coordinate >=4, with no
canonicality premise on that abort case. Successful cases require only
canonical input and coordinate<4: the named arithmetic/index domain, owed by
callers. No external contract or PlatformWord64 hypothesis. No direct wrapping
site in this helper; arithmetic callees reuse their proved no-wrap facts.
The target is the existing exact quadratic tower, with literal basis
(1,i,u,iu). This is a local source-helper refinement, not yet a PackBasis
instance, full maskValue refinement or semantic endpoint.

Full statements (source line references below):

```lean
theorem mask_cm31_mul_i_refines (x : aspis_core.field.CM31) (hx : CanonCM31 x) :
    ∃ z, cm31_mul_i x = .ok z ∧ CanonCM31 z ∧ absCM31 z = maskI * absCM31 x

theorem mask_cm31_mul_r_refines (x : aspis_core.field.CM31) (hx : CanonCM31 x) :
    ∃ z, cm31_mul_r x = .ok z ∧ CanonCM31 z ∧ absCM31 z = qm31R * absCM31 x

theorem mask_mul_tower_basis_refines (x : aspis_core.field.QM31) (j : Usize)
    (hx : CanonQM31 x) (hj : j.val < 4) :
    ∃ z, mul_tower_basis x j = .ok z ∧ CanonQM31 z ∧
      absQM31 z = exactMaskBasis ⟨j.val,hj⟩ * absQM31 x

theorem mask_mul_tower_basis_outside (x : aspis_core.field.QM31) (j : Usize)
    (hj : 4 ≤ j.val) : mul_tower_basis x j = Result.fail .panic
```

Source declaration lines: mask_cm31_mul_i_refines:12,
mask_cm31_mul_r_refines:20, mask_mul_tower_basis_refines:36,
mask_mul_tower_basis_outside:52. The two local definitions only name literal
model tower elements; no existing model definition changed.

Validation: P2-SEM-r3-maskbasis-2 passed, exit 0, wall 5.06s,
peak RSS 4,171,956 KiB, swap 0, 8 GiB cap/no swap. Every #print axioms is
exactly propext, Classical.choice, Quot.sound. Attempt 1 failed because the
panic branch needed rfl after dispatch; no counterexample or resource failure.
Exact commands, hashes, source revision, receipts, limits and axiom output:
P2-SEM-ROUND3-COMPILES.json. Reused dependency source hashes:
P2-SEM-ROUND3-REUSE.json. Pinned object trees referenced, never copied.
No full regression replay.

Status: target not yet established.
