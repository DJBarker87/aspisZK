# P2-SEM round 3

Merged origin/future-version first (9b8456a81ece1fc5a30747306287ca60d3449a48, incoming
28cf5dae021e2f194b8c5e53e086e95c88ec3ec2). Read /Users/dominic/ZK/AGENTS.md completely. Pinned environment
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

## Actual coefficient overwrite steps

AspisSemanticMaskScatter.lean establishes a generic bounded coefficient write,
the exact low-two-bits/modulo-four identity, and both emitted scatter loop
bodies against the existing model exponent tables and literal tower basis.
The bodies prove range progress, exact overwritten coefficient, preservation
of every other coefficient and preservation of canonicality. Their domain is
s<e<=16 (or 10) and canonical input columns. Initial coefficient canonicality
is required only by the canonicality implication, not by the exact overwrite.
These are local source-helper refinements, not yet full scatter or maskValue.
No external, width or arithmetic-result premise. The reused range-step proof
derives increment safety from s<e; bitwise masking has no wrapping arithmetic.

```lean
-- line 13
theorem mask_coefficient_update (a : MaskCoefficients) (i : Usize)
    (x : aspis_core.field.QM31) (hi : i.val < 27) :
    ∃ b, Array.update a i x = .ok b ∧
      ∀ j, arrayAt b j = if j.val = i.val then x else arrayAt a j

-- line 24
theorem mask_basis_index (i : Usize) : (i &&& 3#usize).val = i.val % 4

-- line 30
theorem mask_scatter_c1_step (a : Array aspis_core.field.QM31 16#usize)
    (coeff : MaskCoefficients) (s e : Usize) (hs : s.val < e.val) (he : e.val ≤ 16)
    (ha : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ t b, t.val = s.val+1 ∧
      state_only_selected_mask_value_loop0.body a {start:=s, «end»:=e} coeff =
        .ok (.cont ({start:=t, «end»:=e}, b)) ∧
      (∀ j, absQM31 (arrayAt b j) =
        if j.val = (R0P.Mask.factorExponent ⟨s.val,by omega⟩).val then
          exactMaskBasis ⟨s.val%4, Nat.mod_lt _ (by decide)⟩ *
            absQM31 (arrayAt a ⟨s.val,by scalar_tac⟩)
        else absQM31 (arrayAt coeff j)) ∧
      ((∀ j, CanonQM31 (arrayAt coeff j)) →
        ∀ j, CanonQM31 (arrayAt b j))

-- line 66
theorem mask_scatter_only_step (a : Array aspis_core.field.QM31 10#usize)
    (coeff : MaskCoefficients) (s e : Usize) (hs : s.val < e.val) (he : e.val ≤ 10)
    (ha : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ t b, t.val = s.val+1 ∧
      state_only_selected_mask_value_loop1.body a {start:=s, «end»:=e} coeff =
        .ok (.cont ({start:=t, «end»:=e}, b)) ∧
      (∀ j, absQM31 (arrayAt b j) =
        if j.val = (R0P.Mask.maskOnlyFactorExponent ⟨s.val,by omega⟩).val then
          exactMaskBasis ⟨s.val%4, Nat.mod_lt _ (by decide)⟩ *
            absQM31 (arrayAt a ⟨s.val,by scalar_tac⟩)
        else absQM31 (arrayAt coeff j)) ∧
      ((∀ j, CanonQM31 (arrayAt coeff j)) →
        ∀ j, CanonQM31 (arrayAt b j))
```

maskscatter-4 passed: exit 0, wall 4.73s, peak RSS 4,178,816 KiB,
swap 0. All four axioms audits exactly propext, Classical.choice, Quot.sound.
Attempts 1-3 exposed tuple-bind simplification, a let alias, implication
parentheses and library theorem naming; all failures retained, no resource
failure. Exact commands/hashes/revisions/receipts are in ROUND3-COMPILES.json.

## Complete scatter loops

AspisSemanticMaskScatterLoops.lean proves successful return, canonicality and
exact pointwise sequential-overwrite semantics for each complete emitted
scatter loop, from arbitrary starting range and coefficient array. The result
is the mathematical fold over the corresponding existing exponent map and
literal tower products. This is a complete source-loop refinement to the
explicit overwrite fold; conversion of that fold to the polynomial/maskValue
sum is separate. Hypotheses: range end<=16 (or 10), canonical input columns
and starting coefficients. An exhausted range returns its input, including
start>end. No success, prepared-state or final polynomial equation is assumed.
No width or external-contract premise; range progress safety is reused.

```lean
-- line 23
theorem mask_scatter_c1_loop (a : Array aspis_core.field.QM31 16#usize)
    (coeff : MaskCoefficients) (s e : Usize) (he : e.val ≤ 16)
    (ha : ∀ j, CanonQM31 (arrayAt a j))
    (hc : ∀ j, CanonQM31 (arrayAt coeff j)) :
    ∃ b, state_only_selected_mask_value_loop0 {start:=s, «end»:=e} a coeff = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      coefficientView b = scatterApply
        ((c1ScatterTerms a).drop s.val |>.take (e.val-s.val)) (coefficientView coeff)

-- line 74
theorem mask_scatter_only_loop (a : Array aspis_core.field.QM31 10#usize)
    (coeff : MaskCoefficients) (s e : Usize) (he : e.val ≤ 10)
    (ha : ∀ j, CanonQM31 (arrayAt a j))
    (hc : ∀ j, CanonQM31 (arrayAt coeff j)) :
    ∃ b, state_only_selected_mask_value_loop1 {start:=s, «end»:=e} a coeff = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      coefficientView b = scatterApply
        ((onlyScatterTerms a).drop s.val |>.take (e.val-s.val)) (coefficientView coeff)
```

scatterloops-2 passed: exit 0, wall 5.74s, peak RSS 4,180,888 KiB,
swap 0; both axiom audits exactly propext, Classical.choice, Quot.sound.
Attempt 1 hit simplifier recursion while rewriting Fin.ext_iff globally;
replacement uses one explicit equality-of-index proposition at the changed
coordinate. No recursion/resource limit was raised. No full manifest replay.

## Scatter sparsity before polynomial evaluation

AspisSemanticMaskSparsity.lean proves that both exponent maps are injective,
their images are disjoint, and the full combined overwrite fold preserves
cell 23 exactly for arbitrary initial coefficient functions. These are
mathematical shape results about the unchanged tables and proven scatter
fold; they do not by themselves assert the final emitted mask equation.
The only generic premise is absence of a coordinate from the input terms
in scatterApply_absent, its named sparse-coordinate domain. Both specialized
table/degree-23 theorems have no hypotheses. No external or width contracts.

```lean
-- line 9
theorem mask_scatter_exponents_unique :
    Function.Injective R0P.Mask.factorExponent ∧
    Function.Injective R0P.Mask.maskOnlyFactorExponent ∧
    (∀ i j, R0P.Mask.factorExponent i ≠ R0P.Mask.maskOnlyFactorExponent j)

-- line 30
theorem scatterApply_absent (terms : List (Fin 27 × QM31Exact))
    (f : Fin 27 → QM31Exact) (j : Fin 27) (h : ∀ t ∈ terms, j ≠ t.1) :
    scatterApply terms f j = f j

-- line 41
theorem mask_scatter_degree23 (a : Array aspis_core.field.QM31 16#usize)
    (m : Array aspis_core.field.QM31 10#usize) (f : Fin 27 → QM31Exact) :
    scatterApply (onlyScatterTerms m) (scatterApply (c1ScatterTerms a) f) 23 = f 23
```

masksparsity-1 passed: exit 0, wall 3.85s, peak RSS 4,172,488 KiB,
swap 0. Axioms: uniqueness propext/Quot.sound; other two exactly the accepted
three logical axioms. Full exact receipts in ROUND3-COMPILES.json.

## Full selected-mask execution to scatter/Horner expression

AspisSemanticSelectedMask.lean composes both complete scatter loops, the
existing symbolic prepared Horner refinement, the model linear forms, the
power chain, and final arithmetic into actual successful execution of the
whole pinned state_only_selected_mask_value. It proves canonical output and
the exact scatter/Horner expression plus the explicit-g term. This is a
whole source-function refinement to that explicit polynomial representation;
it does NOT yet identify the scatter/Horner expression with R0P.Mask.maskValue
or instantiate the acceptance model's PackBasis/wide carrier.

All premises are canonicality of source columns, g and point entries, exactly
the named field domain. Initial coefficient zero/canonicality, source bounds,
preparation behavior and every intermediate canonicality are proved inside.
No function-success hypothesis, external contract or platform width premise.

```lean
-- line 15
theorem coefficientView_list (b : MaskCoefficients) :
    b.val.map absQM31 = List.ofFn (coefficientView b)

-- line 22
theorem selected_mask_scatter_horner_refines
    (a : Array aspis_core.field.QM31 16#usize)
    (m : Array aspis_core.field.QM31 10#usize) (g : aspis_core.field.QM31)
    (point : Array aspis_core.field.QM31 10#usize)
    (ha : ∀ j, CanonQM31 (arrayAt a j)) (hm : ∀ j, CanonQM31 (arrayAt m j))
    (hg : CanonQM31 g) (hp : ∀ j, CanonQM31 (arrayAt point j)) :
    ∃ out, state_only_selected_mask_value a m g point = .ok out ∧ CanonQM31 out ∧
      absQM31 out = maskHorner
        (scatterApply (onlyScatterTerms m) (scatterApply (c1ScatterTerms a) (fun _ => 0)))
        (R0P.Mask.maskLinear 0 (fun j => absQM31 (arrayAt point j))) +
        (1 + R0P.Mask.maskLinear 16 (fun j => absQM31 (arrayAt point j)) ^ 26) * absQM31 g
```

selectedmask-3 passed: exit 0, wall 4.11s, peak RSS 4,176,592 KiB,
swap 0. Both audits exactly propext, Classical.choice, Quot.sound.
Attempts 1-2 failed on array-repeat simplification, list take/map lemmas,
Fin numeral instances and a let alias; replacement uses symbolic repeat reads
and explicit list bounds, not concrete evaluation. Receipts retained.

## Symbolic polynomial algebra

AspisSemanticMaskPolynomial.lean identifies the 27-coefficient symbolic Horner
expression with its mathematical power sum, and proves a generic weighted-sum
law for distinct writes into zero coordinates. This is model/list algebra,
not an assumed source result. Generic hypotheses: the coordinate overwritten
is initially zero; or the write list has distinct keys and all overwritten
coordinates are initially zero. These are the sparse polynomial domain, to be
discharged at the actual two scatter tables. No hypotheses in maskHorner_sum.
The polynomial keeps all field values symbolic; expanding 27 formal
coefficients does not evaluate any concrete recurrence cell.

```lean
-- line 11
theorem maskHorner_sum (f : Fin 27 → QM31Exact) (x : QM31Exact) :
    maskHorner f x = ∑ e : Fin 27, x^e.val * f e

-- line 17
theorem coefficient_sum_write (f : Fin 27 → QM31Exact) (w : Fin 27 → QM31Exact)
    (j : Fin 27) (v : QM31Exact) (hz : f j = 0) :
    (∑ e, w e * (if e=j then v else f e)) = (∑ e, w e * f e) + w j * v

-- line 29
theorem scatterApply_sum (terms : List (Fin 27 × QM31Exact))
    (f w : Fin 27 → QM31Exact)
    (hd : terms.Pairwise (fun a b => a.1 ≠ b.1))
    (hz : ∀ t ∈ terms, f t.1 = 0) :
    (∑ e, w e * scatterApply terms f e) = (∑ e, w e * f e) +
      (terms.map (fun t => w t.1 * t.2)).sum
```

maskpoly-1 passed: exit 0, wall 7.74s, peak RSS 4,160,612 KiB,
swap 0; all three axiom audits exactly propext, Classical.choice, Quot.sound.

## Exact scatter polynomial identity

AspisSemanticMaskSum.lean discharges the disjoint-write and initially-zero
preconditions for the two actual exponent maps. It identifies the complete
scatter/Horner expression with exactly the sixteen c1 and ten mask-only
power/basis sums. Both theorems are mathematical identities with no hypotheses,
for arbitrary source arrays/field x; the source theorem separately requires
canonicality to execute arithmetic. No model or source changed.

```lean
-- line 8
theorem mask_scatter_terms_pairwise (a : Array aspis_core.field.QM31 16#usize)
    (m : Array aspis_core.field.QM31 10#usize) :
    (c1ScatterTerms a ++ onlyScatterTerms m).Pairwise (fun a b => a.1 ≠ b.1)

-- line 30
theorem mask_scatter_horner_sum (a : Array aspis_core.field.QM31 16#usize)
    (m : Array aspis_core.field.QM31 10#usize) (x : QM31Exact) :
    maskHorner (scatterApply (onlyScatterTerms m) (scatterApply (c1ScatterTerms a) (fun _ => 0))) x =
      (∑ c : Fin 16, x^(R0P.Mask.factorExponent c).val *
        (exactMaskBasis ⟨c.val%4,Nat.mod_lt _ (by decide)⟩ * absQM31 (arrayAt a ⟨c.val,by have := c.isLt; scalar_tac⟩))) +
      ∑ c : Fin 10, x^(R0P.Mask.maskOnlyFactorExponent c).val *
        (exactMaskBasis ⟨c.val%4,Nat.mod_lt _ (by decide)⟩ * absQM31 (arrayAt m ⟨c.val,by have := c.isLt; scalar_tac⟩))
```

masksum-2 passed: exit 0 (exact wall/RSS/swap in compile JSON), logical
axioms only. Attempt 1 needed a final definitional function-composition
reduction; no counterexample or resource failure. No full replay.

## Complete selected-mask source-to-model refinement

AspisSemanticMaskModel.lean closes state_only_selected_mask_value against the
unchanged R0P.Mask.maskValue, instantiated in the model WideExact carrier with
the existing AspisR1.ConcretePackBasis.basis. The result is actual successful
execution, canonical output, and equality under the exact QM31-to-WideExact
algebra map. exact_mask_basis_model identifies every literal basis element;
mask_linear_embed transports the existing model linear form. Independence
is supplied by the existing concrete model basis theorem, not a hypothesis or
a new structure carrying the needed result.

Hypotheses: canonical a/m/g/point inputs only, the named field domain. These
remain obligations on callers. No precondition on field values, no honest-run
restriction, no external contract, no PlatformWord64, no success/equality
assumption. This closes the selected-mask helper, not semantic_packed,
composition_parts, terminal_parts, carried transcript fields or EquationEndpoint.

```lean
-- line 11
theorem exact_mask_basis_model (j : Fin 4) :
    maskEmbed (exactMaskBasis j) = R0P.Mask.towerBasis AspisR1.ConcretePackBasis.basis j

-- line 19
theorem mask_linear_embed (family : Nat) (alpha : Fin 10 → QM31Exact) :
    maskEmbed (R0P.Mask.maskLinear family alpha) =
      R0P.Mask.maskLinear family (fun j => maskEmbed (alpha j))

-- line 26
theorem state_only_selected_mask_value_refines
    (a : Array aspis_core.field.QM31 16#usize)
    (m : Array aspis_core.field.QM31 10#usize) (g : aspis_core.field.QM31)
    (point : Array aspis_core.field.QM31 10#usize)
    (ha : ∀ j, CanonQM31 (arrayAt a j)) (hm : ∀ j, CanonQM31 (arrayAt m j))
    (hg : CanonQM31 g) (hp : ∀ j, CanonQM31 (arrayAt point j)) :
    ∃ out, aspis_core.state_only_hiding.state_only_selected_mask_value a m g point = .ok out ∧
      CanonQM31 out ∧ maskEmbed (absQM31 out) =
        R0P.Mask.maskValue AspisR1.ConcretePackBasis.basis
          (fun c => maskEmbed (absQM31 (arrayAt a ⟨c.val,by have := c.isLt; scalar_tac⟩)))
          (fun c => maskEmbed (absQM31 (arrayAt m ⟨c.val,by have := c.isLt; scalar_tac⟩)))
          (maskEmbed (absQM31 g)) (fun j => maskEmbed (absQM31 (arrayAt point j)))
```

maskmodel-2 passed: exit 0, wall 36.61s, peak RSS 4,187,444 KiB,
swap 0; all three audits exactly propext, Classical.choice, Quot.sound.
Attempt 1 needed numeral transport through the algebra map. The complete
34-module local dependency closure source-hash matches the reused host source
sets: ROUND3-DEPENDENCIES.json. No objects copied, no dependency rebuild.

## Cadence correction

The masksum source/record commit 2126809a11b was made before collecting its
final receipt. The statement in that commit that it passed was premature.
The subsequently collected masksum-2 result is exit 0, wall 9.61s, peak RSS
4,174,188 KiB, swap 0; both axioms audits exactly the accepted three logical
axioms. The dependent maskmodel launch waited on the exclusive local lane lock
until predecessor completion. There was no scope overlap or dependent missing
object run. This deviation is retained rather than hidden; future commits wait
for the collected receipt.

## Poseidon arithmetic start

AspisSemanticPoseidonArithmetic.lean proves the actual state-only pow5 helper
against existing R0P.poseidonPow5, exact output limb order, total pinned
reduce_u62-wrapper behavior, and raw reconstruction on every four-u64 array.
These are local source-helper refinements, not the complete projected oracle,
internal/external linear kernels, raw-producing bounds or freeze item 7.

pow5 requires canonical input, the named field domain. Other theorems have no
hypotheses: the pinned reduce_u62 wrapper calls the total reduce_u64 helper.
The Rust debug-domain bound <2^62 is not silently imposed or assumed and
remains a caller arithmetic obligation in the raw-producing kernels. Total
emitted reduction outside that domain is proved rather than omitted.
No external or width contract is used; no direct wrapping site is introduced.

```lean
-- line 12
theorem state_poseidon_pow5_refines (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    ∃ z, pow5 x = .ok z ∧ CanonQM31 z ∧ absQM31 z = R0P.poseidonPow5 (absQM31 x)

-- line 22
theorem state_extension_limbs (x : aspis_core.field.QM31) :
    extension_limbs x = .ok (Array.make 4#usize [x.c0.a,x.c0.b,x.c1.a,x.c1.b])

-- line 28
theorem state_reduce_u62_total (x : U64) :
    ∃ z, aspis_core.field.M31.reduce_u62 x = .ok z ∧ CanonM31 z ∧
      absM31 z = (x.val : M31Exact)

-- line 36
theorem state_extension_from_raw_refines (a : Array U64 4#usize) :
    ∃ z, extension_from_raw_limbs a = .ok z ∧ CanonQM31 z ∧
      absQM31 z = (⟨⟨((arrayAt a ⟨0,by scalar_tac⟩).val : M31Exact),
        ((arrayAt a ⟨1,by scalar_tac⟩).val : M31Exact)⟩,
        ⟨((arrayAt a ⟨2,by scalar_tac⟩).val : M31Exact),
        ((arrayAt a ⟨3,by scalar_tac⟩).val : M31Exact)⟩⟩ : QM31Exact)
```

poseidonarith-2 passed: exit 0, wall 4.29s, peak RSS 3,947,200 KiB,
swap 0; all four axiom audits exactly propext, Classical.choice, Quot.sound.
Attempt 1 needed explicit small Usize index-value normalization. No resource
failure, cap increase or counterexample. Final pinned environment check again
passed all four hashes; lane disk footprint 12,832,284 bytes (<3 GiB).

## Final audit and handoff

ROUND3-FINAL-AUDIT.json records every final theorem's full statement, exact
source line, source SHA256, matching successful attempt, command, source
revision, resource receipt and axiom set. It checks all 10 final modules and
29 declarations against existing passing receipts without rerunning Lean.
All final axiom sets are subsets of propext, Classical.choice, Quot.sound.
No pinned external axiom appears, so there are no external trust-row contracts
to list for these results. No sorry/admit, native_decide/ofReduceBool, new
axiom or opaque declaration occurs in committed sources. The refreshed
ROUND3-DEPENDENCIES.json verifies all 35 local transitive dependencies against
source-hash-matching host sources and existing objects on the referenced path.
Exact source-only head: fb310813d51. No full manifest or unrelated suite rerun.

Established this round: complete state_only_selected_mask_value source-to-model
refinement to existing R0P.Mask.maskValue in WideExact with existing concrete
independent packing basis; tower-basis whole-domain dispatch/panic;
selected linear forms; exact complete coefficient scatter loops; injective,
disjoint exponent maps and degree-23 preservation; sparse scatter polynomial
identity; Poseidon pow5 and exact/total raw limb conversion helpers.

Retained assumptions: canonical source field inputs at the mask and sbox;
bounded ranges for generic scatter helper calls, discharged internally in the
full mask theorem. No cryptographic, external-library or width premise added.
No public parser success or decoded-statement correctness assumed/proved here.

Validation run: individually capped 4.36.0-rc2 compiles, smallest changed
predecessor first, and per-theorem axioms audits. Reused by reference: pinned
emission/model/environment and hash-matched ABS/codec/lane objects. Every
compile passed the HOLD check; the local exclusive lock serialized scopes.
No memory kill, cap escalation, concrete huge recurrence, new key or key cleanup.
The premature masksum commit is disclosed above.

Remaining: freeze item 7 (copy tensor finish/endpoint accumulation, windowed
patterns, packed selectors and semantic public-digest/absorption/path/occupancy
optimizations); full raw-limb Poseidon internal/external rounds, interpolated
pairs and state-only projected oracle; semantic_packed; composition_parts;
terminal_parts; verify_unobserved's EquationEndpoint and the handed-on fields
sem.claims, sem.extra, sem.before_z1, sem.roots, sem.alpha and sem.z. These
remain proof obligations, not assumptions hidden in the new mask theorem.
R-BIND retains the public parse join; the future semantic join must take its
decoded public statement as input. No environment blocker or counterexample
was found this round. The dependency blocker for composition_parts remains
the unproved full Poseidon/copy/semantic optimized-kernel instances.

Next concrete deliverable: internal_linear_lazy's ordered limb sums and shifts,
with explicit u64/usize no-wrap bounds, followed by the raw external matrix
and prepared-dot/refined interpolation joins. Then compose the whole projected
oracle before attempting composition_parts and terminal_parts.

Status: target not yet established.
