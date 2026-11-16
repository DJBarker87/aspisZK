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

## Selected mask linear forms

AspisSemanticMaskLinears.lean proves actual success and canonicality for the
complete selected_mask_linears, equating both outputs to the unchanged
R0P.Mask.maskLinear families 0 and 16 at QM31Exact. This closes this helper;
it does not assert full maskValue or any endpoint. Only premise: every point
entry canonical, the named arithmetic domain. mask_linears_step additionally
requires canonical starting accumulators and 0<i<=10, its exact in-bounds
step domain. Every decrement no-wrap fact is derived from i>0 using the
width-generic prior theorem; there is no width or external contract premise.
The ten symbolic steps use named arithmetic lemmas, with no field evaluation.
The finite-sum algebra expands ten indices only. norm_num normalizes the small
Fin indices, not a recurrence or concrete field value.

```lean
-- line 11
theorem mask_linears_step (point : Array aspis_core.field.QM31 10#usize)
    (s w : aspis_core.field.QM31) (i : Usize)
    (hs : CanonQM31 s) (hw : CanonQM31 w)
    (hp : ∀ j, CanonQM31 (arrayAt point j)) (hi : 0 < i.val) (hb : i.val ≤ 10) :
    ∃ s' w', selected_mask_linears_loop point s w i =
        selected_mask_linears_loop point s' w' (Usize.wrapping_sub i 1#usize) ∧
      CanonQM31 s' ∧ CanonQM31 w' ∧
      absQM31 s' = absQM31 s + absQM31 (arrayAt point ⟨i.val-1, by scalar_tac⟩) ∧
      absQM31 w' = absQM31 w + if i.val = 1 then 0 else absQM31 s'

-- line 47
theorem selected_mask_linears_refines (point : Array aspis_core.field.QM31 10#usize)
    (hp : ∀ j, CanonQM31 (arrayAt point j)) :
    ∃ a b, selected_mask_linears point = .ok (a,b) ∧
      CanonQM31 a ∧ CanonQM31 b ∧
      absQM31 a = R0P.Mask.maskLinear 0 (fun j => absQM31 (arrayAt point j)) ∧
      absQM31 b = R0P.Mask.maskLinear 16 (fun j => absQM31 (arrayAt point j))
```

masklinears-4: exit 0, wall 12.05s, peak RSS 4,196,788 KiB, swap 0.
Both axiom audits exactly propext, Classical.choice, Quot.sound. Attempts 1-3
failed on Usize/Fin index normalization, tuple bind exposure and redundant
closed-goal tactics; no counterexample, memory failure or cap increase.
All receipts retained in ROUND3-COMPILES.json; no full replay.
