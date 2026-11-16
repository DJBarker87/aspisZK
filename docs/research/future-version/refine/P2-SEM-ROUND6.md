# P2-SEM round 6

Continuation from source-only 96cbc4bca3e, record head 9cb1cf9cfb1.
Read /Users/dominic/ZK/AGENTS.md completely and host W/p0/sem/LEAD-NOTES.md.
The initial check_env.sh passed all four pinned emission hashes. No HOLD at
first launch. No Rust, emission, model, library or wallet/account key changed.

The binding endpoint target is the hypothesis `hsem` of acceptance_join,
with `Messages.transcript D X mpub (codecModelBytes proof) parsed H 40`.
It is not the bare all-transcript SemEndpoint. DigFact_guard is authorized
only for tag = 2 ∧ Schedule ∧ ∃ i, Fields, pending P0-DIG's producer theorem.
No such hypothesis has yet been used by the arithmetic lemmas below.

All compile attempts are focused single-module jobs through FV_CAP_G=8
fv_slot.sh, lean -j1 -M7000 -DElab.async=false, one lane scope at a time,
with HOLD checked immediately before launch. Sources are replaced by
write-new/rename. ROUND6-COMPILES.json records exact source hashes/revisions,
commands, admission, cgroup limits, status, time/RSS/swap and all axiom output.
Dependencies are reused by reference from the existing lane and named overlays.
No package-wide or frozen-manifest replay has run.

## Packed arithmetic tail (work in progress)

Attempts packedtail-1 and -2 were admitted immediately. They failed on local
numeral-cast normalization, definitional equality of let-bound limbs, and
coordinate simplification. Neither failure was a counterexample or a memory
kill. The arithmetic site inequalities themselves elaborated. The replacement
keeps the explicit per-site no-wrap proofs and narrows coordinate simplification.

Status: target not yet established.

## Compiled packed tail

AspisSemanticPoseidonPackedTail.lean:61 (statement below).

```lean
theorem state_packed_tail (a : Array (Array U64 4#usize) 4#usize)
    (hs : ∀ o j, (arrayAt (arrayAt a o) j).val < 15032385529) :
    (∀ j, (arrayAt (statePackedTail a) j).val < 2^62) ∧
      stateTower (fun j => ((arrayAt (statePackedTail a) j).val : M31Exact)) =
        stateTower (fun j => ((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) j).val : M31Exact)) +
        (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) *
          stateTower (fun j => ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) j).val : M31Exact)) +
        AspisWideTower.wideU *
          stateTower (fun j => ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) j).val : M31Exact)) +
        ((⟨AspisWideTower.cm31I,0⟩ : QM31Exact)*AspisWideTower.wideU) *
          stateTower (fun j => ((arrayAt (arrayAt a ⟨3,by scalar_tac⟩) j).val : M31Exact))
```

Local arithmetic/source-helper theorem. Under the strict 7P raw matrix bound,
every emitted tail multiplication, addition and subtraction is exact (proved
site by site), each output is below 2^62, and its tower value equals the existing
i/u packing of the four symbolic raw rows. The matrix bound is the only
hypothesis; the compiled state_packed_matrix_bound supplies it for canonical
inputs. It is not yet the whole local packed source function or projected oracle.
No external contract or platform-width premise. Audit: propext, Classical.choice,
Quot.sound only. P2-SEM-r6-packedtail-6: exit 0, wall 41.51s, peak RSS
4,290,252 KiB, swap 0. Full command/source hash/revision/cgroup receipt in
ROUND6-COMPILES.json. Attempts 3–5 also failed locally; final replacement clears
proved let definitions and uses the Fin bound directly rather than applying
scalar_tac to the accumulated context. No resource cap was increased.
ROUND6-DEPENDENCIES.json source-matches all 41 reused local dependencies.

Status: target not yet established.

## Complete local packed source bridge

AspisSemanticPoseidonLocalPacked.lean:11

```lean
theorem state_external_local_packed_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (a b c d : aspis_core.field.QM31)
    (ha : CanonQM31 a) (hb : CanonQM31 b) (hc : CanonQM31 c) (hd : CanonQM31 d) :
    ∃ out, external_local_packed (Array.make 4#usize [a,b,c,d]) = .ok out ∧ CanonQM31 out ∧
      absQM31 out = R0P.poseidonPackingFormula
        (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (R0P.poseidonMat4 ![absQM31 a,absQM31 b,absQM31 c,absQM31 d])
```

Source-to-model refinement of the actual external_local_packed on arbitrary
canonical four-lane input. Proves successful source execution, canonical output,
and equality with unchanged R0P.poseidonMat4 followed by poseidonPackingFormula.
All matrix row bounds and tail reducer/wrapping domains are discharged internally.
Premises: canonicality of each source input (named arithmetic domain) and the
existing AspisContracts.CoreArraySliceOps.arrayMap library contract, CoreArraySliceOps
HM-D trust row, same sequential ordered FnMut map contract used in round 5.
No source-success/model-equation/width premise. It is not the full external packed
layer, round pair or projected oracle. Audit: propext, Classical.choice, Quot.sound,
core.array.Array.map (pinned external; CoreArraySliceOps HM-D under explicit contract).
P2-SEM-r6-localpacked-3: exit 0, wall 32.66s, peak RSS 4,200,080 KiB, swap 0.
Attempts 1–2 failed only at the final row-identity rewrite; replacement explicitly
composes the four row equalities. Full receipts in ROUND6-COMPILES.json.

Status: target not yet established.

## Compiled AspisSemanticPoseidonInterpolateLimb

Prove exact three-product constant interpolation. Local source-helper refinement of interpolate_three_constant_limb: canonical input limbs and constants imply actual success, canonical output, and the ordered model three-product sum. These six canonical bounds are the arithmetic domain named by the brief; column/table callers must discharge them. Every multiply and sum wrapping site is proved below u64 size. No external contract is needed. Attempts 1–2 failed only at reducer-wrapper composition; attempt 1 waited 163 seconds for admission. The corrected proof names the source wrapper argument before applying the underlying reducer result.

AspisSemanticPoseidonInterpolateLimb.lean:11

```lean
theorem state_interpolate_three_limb (w0 w1 w2 k0 k1 k2 : U32)
    (hw0 : w0.val<2147483647) (hw1 : w1.val<2147483647) (hw2 : w2.val<2147483647)
    (hk0 : k0.val<2147483647) (hk1 : k1.val<2147483647) (hk2 : k2.val<2147483647) :
    ∃ out, interpolate_three_constant_limb w0 w1 w2 k0 k1 k2 = .ok out ∧ CanonM31 out ∧
      absM31 out = (w0.val : M31Exact)*(k0.val : M31Exact) +
        (w1.val : M31Exact)*(k1.val : M31Exact) +
        (w2.val : M31Exact)*(k2.val : M31Exact)
```

Validation: P2-SEM-r6-interplimb-3: exit 0, wall 0:06.17, peak RSS 4177940 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_interpolate_three_limb: propext, Classical.choice, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonPackedGroups

Prove complete packed Poseidon group loop. Local source-loop refinement: each actual four-lane read, local matrix-and-pack call, bounded output write and loop increment succeeds; the complete loop builds the existing model matrix packing for each processed group. State and output canonicality are the named input domains; active group less than four is required only by the step and discharged by the complete loop. Exhausted starts preserve outputs. The unchanged named arrayMap contract is inherited from local packing. This does not yet include the packed column-sum addition. Attempt 1 failed only at typeclass-monad normalization; the replacement normalizes that bind explicitly.

AspisSemanticPoseidonPackedGroups.lean:16

```lean
theorem state_packed_group_step (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state : Array aspis_core.field.QM31 16#usize)
    (out : Array aspis_core.field.QM31 4#usize) (g : Usize) (hg : g.val < 4)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (ho : ∀ j, CanonQM31 (arrayAt out j)) :
    ∃ b, external_linear_packed_loop.body state out g =
        .ok (.cont (b,Usize.wrapping_add g 1#usize)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val=g.val then
        stateGroupPack state ⟨g.val,hg⟩ else absQM31 (arrayAt out j))
```

AspisSemanticPoseidonPackedGroups.lean:58

```lean
theorem state_packed_group_loop (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state : Array aspis_core.field.QM31 16#usize)
    (out : Array aspis_core.field.QM31 4#usize) (g : Usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (ho : ∀ j, CanonQM31 (arrayAt out j)) :
    ∃ b, external_linear_packed_loop state out g = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if g.val ≤ j.val then
        stateGroupPack state ⟨j.val,by have := j.isLt; scalar_tac⟩ else absQM31 (arrayAt out j))
```

Validation: P2-SEM-r6-packedgroups-2: exit 0, wall 0:07.18, peak RSS 4201180 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_packed_group_step: propext,  Classical.choice,  Quot.sound,  core.array.Array.map
AspisRefine.Semantic.state_packed_group_loop: propext,  Classical.choice,  Quot.sound,  core.array.Array.map
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonMap4

Prove packed external sum-add map. Local source-helper refinement of the actual four-element captured-sum map, under canonical source elements, canonical captured sum, and the existing named arrayMap contract. The array eta lemma has no premise. The map proves actual success, canonicality, and pointwise abstract addition; it does not yet prove the captured sum was computed by external_linear_packed. Attempts 1–3 fixed the Std.Array extensionality name, the literal natural length, tuple reduction, and explicit numeral-index instances. All are local elaboration failures; no model or hypothesis scope changed.

AspisSemanticPoseidonMap4.lean:11

```lean
theorem state_array4_eta {α : Type} (a : Array α 4#usize) :
    a = Array.make 4#usize [arrayAt a ⟨0,by scalar_tac⟩,arrayAt a ⟨1,by scalar_tac⟩,
      arrayAt a ⟨2,by scalar_tac⟩,arrayAt a ⟨3,by scalar_tac⟩]
```

AspisSemanticPoseidonMap4.lean:23

```lean
theorem state_packed_map4 (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (a : Array aspis_core.field.QM31 4#usize) (sum : aspis_core.field.QM31)
    (ha : ∀ j, CanonQM31 (arrayAt a j)) (hs : CanonQM31 sum) :
    ∃ b, core.array.Array.map
        external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31 a sum = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = absQM31 (arrayAt a j)+absQM31 sum)
```

Validation: P2-SEM-r6-map4-4: exit 0, wall 0:03.41, peak RSS 4178972 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_array4_eta: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_packed_map4: propext,  Classical.choice,  Quot.sound,  core.array.Array.map
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonPackedExternal

Refine complete packed Poseidon external layer. The model helper proves packing distributes over the existing four-group external layer on arbitrary symbolic model states. The source-to-model theorem proves actual external_linear_packed success and canonical output, equal to the four group projections of unchanged R0P.poseidonExternalLinear. Only canonical input and the unchanged named arrayMap contract remain; all raw bounds, array reads and writes, group progress, native sum computations and captured-map premises are discharged. Attempts 1–2 fixed model/source index normalization, reused the existing zero lemmas, and made literal source index values explicit. No source or model definition was changed.

AspisSemanticPoseidonPackedExternal.lean:12

```lean
theorem state_packed_external_model (state : Fin 16 → QM31Exact) (g : Fin 4) :
    let groupPack := fun g : Fin 4 => R0P.poseidonPackingFormula
      (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (R0P.poseidonMat4 (fun k : Fin 4 => state ⟨4*g.val+k.val,by omega⟩))
    groupPack g + ((((0+groupPack 0)+groupPack 1)+groupPack 2)+groupPack 3) =
      R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (fun k : Fin 4 => R0P.poseidonExternalLinear state
          ⟨4*g.val+k.val,by have := g.isLt; have := k.isLt; omega⟩)
```

AspisSemanticPoseidonPackedExternal.lean:25

```lean
theorem state_external_packed_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) :
    ∃ out, external_linear_packed state = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ g : Fin 4, absQM31 (arrayAt out g) =
        R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
          (fun k : Fin 4 => R0P.poseidonExternalLinear (fun j => absQM31 (arrayAt state j))
            ⟨4*g.val+k.val,by have := g.isLt; have := k.isLt; omega⟩))
```

Validation: P2-SEM-r6-packedexternal-3: exit 0, wall 0:16.89, peak RSS 4220836 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_packed_external_model: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_external_packed_refines: propext,  Classical.choice,  Quot.sound,  core.array.Array.map
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonPackedRound

Refine complete packed Poseidon full round. The source nonlinear-loop equality identifies identical emitted bodies without evaluating a concrete state. The top source-to-model theorem proves full_round_packed succeeds canonically and equals the four group packings of unchanged R0P.poseidonFullRound for arbitrary canonical state and constant arrays. The only additional premise is the unchanged named arrayMap contract inherited by the packed external layer. All range and array bounds are discharged internally. This is not yet the leading or interpolated round pairs or projected oracle.

AspisSemanticPoseidonPackedRound.lean:11

```lean
theorem state_packed_nonlinear_eq (state constants : Array aspis_core.field.QM31 16#usize)
    (iter : core.ops.range.Range Usize) :
    full_round_packed_loop iter state constants = full_round_loop iter state constants
```

AspisSemanticPoseidonPackedRound.lean:16

```lean
theorem state_full_round_packed_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state constants : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : ∀ j, CanonQM31 (arrayAt constants j)) :
    ∃ out, full_round_packed state constants = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ g : Fin 4, absQM31 (arrayAt out g) =
        R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
          (fun k : Fin 4 => R0P.poseidonFullRound (fun j => absQM31 (arrayAt state j))
            (fun j => absQM31 (arrayAt constants j))
            ⟨4*g.val+k.val,by have := g.isLt; have := k.isLt; omega⟩))
```

Validation: P2-SEM-r6-packedround-1: exit 0, wall 0:03.70, peak RSS 4179824 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_packed_nonlinear_eq: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_full_round_packed_refines: propext,  Classical.choice,  Quot.sound,  core.array.Array.map
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonInterpolateCell

Prove tower reconstruction for three-column interpolation. Local arithmetic/source-helper result: the actual four limb interpolators succeed, reconstruct a canonical QM31, and equal the ordered weighted sum in the existing tower. Premises are canonical source weights and canonical U32 column constants, exactly the arithmetic domain of the limb helper. No external contract is required. The column-loop caller must supply these bounds; no whole column loop or literal table correspondence is assumed or concluded here.

AspisSemanticPoseidonInterpolateCell.lean:11

```lean
theorem state_interpolate_three_value (w0 w1 w2 : aspis_core.field.QM31) (k0 k1 k2 : U32)
    (hw0 : CanonQM31 w0) (hw1 : CanonQM31 w1) (hw2 : CanonQM31 w2)
    (hk0 : k0.val<2147483647) (hk1 : k1.val<2147483647) (hk2 : k2.val<2147483647) :
    ∃ a b c d,
      interpolate_three_constant_limb w0.c0.a w1.c0.a w2.c0.a k0 k1 k2 = .ok a ∧
      interpolate_three_constant_limb w0.c0.b w1.c0.b w2.c0.b k0 k1 k2 = .ok b ∧
      interpolate_three_constant_limb w0.c1.a w1.c1.a w2.c1.a k0 k1 k2 = .ok c ∧
      interpolate_three_constant_limb w0.c1.b w1.c1.b w2.c1.b k0 k1 k2 = .ok d ∧
      CanonQM31 (⟨⟨a,b⟩,⟨c,d⟩⟩ : aspis_core.field.QM31) ∧
      absQM31 (⟨⟨a,b⟩,⟨c,d⟩⟩ : aspis_core.field.QM31) =
        absQM31 w0 * (k0.val : QM31Exact) + absQM31 w1 * (k1.val : QM31Exact) +
          absQM31 w2 * (k2.val : QM31Exact)
```

Validation: P2-SEM-r6-interpcell-1: exit 0, wall 0:04.67, peak RSS 4175516 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_interpolate_three_value: propext, Classical.choice, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonInterpolateColumns

Refine complete three-column constant interpolation. Actual loop and wrapper succeed, preserve canonicality, and yield the ordered three-weight tower interpolation at each processed lane. Premises are canonical source weights and the three column bounds; the loop additionally preserves canonical untouched output lanes. The step requires lane less than sixteen; the loop discharges it and covers arbitrary exhausted starts. The wrapper discharges its zero-initial-output premise. No external contract is required. Literal table callers must supply the column bounds; this module does not assume or establish table transcription. Attempts 1–2 fixed literal source indices and unfolding of the single reconstructed update value.

AspisSemanticPoseidonInterpolateColumns.lean:18

```lean
theorem state_interpolate_column_step (w : Array aspis_core.field.QM31 3#usize)
    (k0 k1 k2 : Array U32 16#usize) (out : Array aspis_core.field.QM31 16#usize)
    (i : Usize) (hi : i.val<16)
    (hw : ∀ j, CanonQM31 (arrayAt w j))
    (hk0 : ∀ j, (arrayAt k0 j).val<2147483647)
    (hk1 : ∀ j, (arrayAt k1 j).val<2147483647)
    (hk2 : ∀ j, (arrayAt k2 j).val<2147483647)
    (hc : ∀ j, CanonQM31 (arrayAt out j)) :
    ∃ b, interpolate_three_constant_columns_loop.body w k0 k1 k2 out i =
        .ok (.cont (b,Usize.wrapping_add i 1#usize)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val=i.val then
        stateInterpolateColumn w k0 k1 k2 j else absQM31 (arrayAt out j))
```

AspisSemanticPoseidonInterpolateColumns.lean:55

```lean
theorem state_interpolate_column_loop (w : Array aspis_core.field.QM31 3#usize)
    (k0 k1 k2 : Array U32 16#usize) (out : Array aspis_core.field.QM31 16#usize) (i : Usize)
    (hw : ∀ j, CanonQM31 (arrayAt w j))
    (hk0 : ∀ j, (arrayAt k0 j).val<2147483647)
    (hk1 : ∀ j, (arrayAt k1 j).val<2147483647)
    (hk2 : ∀ j, (arrayAt k2 j).val<2147483647)
    (hc : ∀ j, CanonQM31 (arrayAt out j)) :
    ∃ b, interpolate_three_constant_columns_loop w k0 k1 k2 out i = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if i.val≤j.val then
        stateInterpolateColumn w k0 k1 k2 j else absQM31 (arrayAt out j))
```

AspisSemanticPoseidonInterpolateColumns.lean:92

```lean
theorem state_interpolate_columns_refines (w : Array aspis_core.field.QM31 3#usize)
    (k0 k1 k2 : Array U32 16#usize)
    (hw : ∀ j, CanonQM31 (arrayAt w j))
    (hk0 : ∀ j, (arrayAt k0 j).val<2147483647)
    (hk1 : ∀ j, (arrayAt k1 j).val<2147483647)
    (hk2 : ∀ j, (arrayAt k2 j).val<2147483647) :
    ∃ out, interpolate_three_constant_columns w k0 k1 k2 = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=stateInterpolateColumn w k0 k1 k2 j)
```

Validation: P2-SEM-r6-interpcolumns-3: exit 0, wall 0:06.36, peak RSS 4165984 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_interpolate_column_step: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_interpolate_column_loop: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_interpolate_columns_refines: propext, Classical.choice, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonConstants

Prove all Poseidon literal constant-table joins. Local source/model data correspondence: every initial, final and internal source constant is below P and its exact-tower cast equals the unchanged R0P transcription at every in-bounds index. There are no hypotheses and no external contract. The proof inspects only fixed table leaves: sixty-four initial, sixty-four final and fourteen internal U32 literals; no recurrence or large arithmetic graph is reduced. Attempt 1 failed because decide did not unfold the opaque source tables; replacement unfolds each selected table leaf and simplifies its scalar value. The compile-free TABLE-PREFLIGHT compares the initial and final literals independently but is not substituted for these Lean proofs.

AspisSemanticPoseidonConstants.lean:10

```lean
theorem state_initial_constant_bound (r : Fin 4) (j : Fin 16) :
    (arrayAt (arrayAt aspis_statement.poseidon2.EXTERNAL_INITIAL r) j).val < 2147483647
```

AspisSemanticPoseidonConstants.lean:16

```lean
theorem state_final_constant_bound (r : Fin 4) (j : Fin 16) :
    (arrayAt (arrayAt aspis_statement.poseidon2.EXTERNAL_FINAL r) j).val < 2147483647
```

AspisSemanticPoseidonConstants.lean:22

```lean
theorem state_initial_constant_model (r : Fin 4) (j : Fin 16) :
    ((arrayAt (arrayAt aspis_statement.poseidon2.EXTERNAL_INITIAL r) j).val : QM31Exact) =
      R0P.poseidonExternalInitial r j
```

AspisSemanticPoseidonConstants.lean:30

```lean
theorem state_final_constant_model (r : Fin 4) (j : Fin 16) :
    ((arrayAt (arrayAt aspis_statement.poseidon2.EXTERNAL_FINAL r) j).val : QM31Exact) =
      R0P.poseidonExternalFinal r j
```

AspisSemanticPoseidonConstants.lean:38

```lean
theorem state_internal_constant_bound (r : Fin 14) :
    (arrayAt aspis_statement.poseidon2.INTERNAL r).val < 2147483647
```

AspisSemanticPoseidonConstants.lean:43

```lean
theorem state_internal_constant_model (r : Fin 14) :
    ((arrayAt aspis_statement.poseidon2.INTERNAL r).val : QM31Exact) = R0P.poseidonInternalConstants r
```

Validation: P2-SEM-r6-constants-2: exit 0, wall 0:14.81, peak RSS 4260060 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_internal_constant_bound: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_internal_constant_model: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_initial_constant_bound: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_final_constant_bound: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_initial_constant_model: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_final_constant_model: propext, Classical.choice, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonM31Round

Refine both M31-constant Poseidon full rounds. Actual ordinary and packed full_round_m31_constants succeed canonically and equal unchanged model full-round operations with the source constants embedded in the existing tower. Canonical state and constants are the named arithmetic domain; the unchanged named arrayMap contract is used by the external layers. The mutable coordinate write, subsequent sbox read, output write, exclusive range and all iteration bounds are proved internally. Generic mutable-array helpers and the literal c0 real-coordinate addition are separately proved. Packed and ordinary nonlinear loops are definitionally identical. Attempts 1–3 fixed the fully qualified Std.Array.set name, the range-record type, and typeclass-monad normalization. No source-success or model equation premise was added.

AspisSemanticPoseidonM31Round.lean:11

```lean
theorem state_array_mut_at {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val<N.val) :
    Array.index_mut_usize a i = .ok (arrayAt a ⟨i.val,hi⟩,Aeneas.Std.Array.set a i)
```

AspisSemanticPoseidonM31Round.lean:16

```lean
theorem state_arrayAt_set {α : Type} {N : Usize} (a : Array α N) (i : Usize) (x : α) (j : Fin N.val) :
    arrayAt (Aeneas.Std.Array.set a i x) j = if j.val=i.val then x else arrayAt a j
```

AspisSemanticPoseidonM31Round.lean:21

```lean
theorem state_qm31_add_m31 (x : aspis_core.field.QM31) (k : U32)
    (hx : CanonQM31 x) (hk : k.val<2147483647) :
    ∃ m, aspis_core.field.M31.add x.c0.a k = .ok m ∧
      CanonQM31 ({x with c0:={x.c0 with a:=m}} : aspis_core.field.QM31) ∧
      absQM31 ({x with c0:={x.c0 with a:=m}} : aspis_core.field.QM31) =
        absQM31 x+(k.val : QM31Exact)
```

AspisSemanticPoseidonM31Round.lean:33

```lean
theorem state_m31_nonlinear_step (state : Array aspis_core.field.QM31 16#usize)
    (constants : Array U32 16#usize) (s e : Usize) (hs : s.val<e.val) (he : e.val≤16)
    (hc : ∀ j, CanonQM31 (arrayAt state j))
    (hk : ∀ j, (arrayAt constants j).val<2147483647) :
    ∃ t b, t.val=s.val+1 ∧
      full_round_m31_constants_loop.body constants {start:=s,«end»:=e} state =
        .ok (.cont ({start:=t,«end»:=e},b)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val=s.val then
        R0P.poseidonPow5 (absQM31 (arrayAt state j)+((arrayAt constants j).val : QM31Exact))
        else absQM31 (arrayAt state j))
```

AspisSemanticPoseidonM31Round.lean:75

```lean
theorem state_packed_m31_nonlinear_eq (state : Array aspis_core.field.QM31 16#usize)
    (constants : Array U32 16#usize) (iter : core.ops.range.Range Usize) :
    full_round_m31_constants_packed_loop iter state constants =
      full_round_m31_constants_loop iter state constants
```

AspisSemanticPoseidonM31Round.lean:81

```lean
theorem state_m31_nonlinear_loop (state : Array aspis_core.field.QM31 16#usize) (constants : Array U32 16#usize)
    (s e : Usize) (he : e.val ≤ 16)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : ∀ j, (arrayAt constants j).val<2147483647) :
    ∃ b, full_round_m31_constants_loop {start:=s,«end»:=e} state constants = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if s.val ≤ j.val ∧ j.val < e.val then
        R0P.poseidonPow5 (absQM31 (arrayAt state j)+((arrayAt constants j).val : QM31Exact))
        else absQM31 (arrayAt state j))
```

AspisSemanticPoseidonM31Round.lean:115

```lean
theorem state_full_round_m31_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state : Array aspis_core.field.QM31 16#usize) (constants : Array U32 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j))
    (hk : ∀ j, (arrayAt constants j).val<2147483647) :
    ∃ out, full_round_m31_constants state constants = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 16, absQM31 (arrayAt out j) =
        R0P.poseidonFullRound (fun k => absQM31 (arrayAt state k))
          (fun k => ((arrayAt constants k).val : QM31Exact)) j)
```

AspisSemanticPoseidonM31Round.lean:138

```lean
theorem state_full_round_m31_packed_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state : Array aspis_core.field.QM31 16#usize) (constants : Array U32 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : ∀ j, (arrayAt constants j).val<2147483647) :
    ∃ out, full_round_m31_constants_packed state constants = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ g : Fin 4, absQM31 (arrayAt out g) =
        R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
          (fun k : Fin 4 => R0P.poseidonFullRound (fun j => absQM31 (arrayAt state j))
            (fun j => ((arrayAt constants j).val : QM31Exact))
            ⟨4*g.val+k.val,by have := g.isLt; have := k.isLt; omega⟩))
```

Validation: P2-SEM-r6-m31round-4: exit 0, wall 0:04.76, peak RSS 4191336 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_full_round_m31_packed_refines: propext,  Classical.choice,  Quot.sound,  core.array.Array.map
AspisRefine.Semantic.state_array_mut_at: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_arrayAt_set: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_qm31_add_m31: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_m31_nonlinear_step: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_packed_m31_nonlinear_eq: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_m31_nonlinear_loop: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_full_round_m31_refines: propext,  Classical.choice,  Quot.sound,  core.array.Array.map
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonLeading

Refine complete leading Poseidon pair. Actual leading_pair_packed succeeds canonically and equals the four group projections of unchanged R0P.poseidonLeadingPair for arbitrary canonical state and absorption arrays. The only library premise is the unchanged named arrayMap contract. Exactly the first eight lanes absorb; the external layer and both initial rounds are composed using compiled literal table joins. The absorption step and arbitrary-range loop separately prove source success and untouched-lane preservation, with range bounds discharged by the leading wrapper. Attempt 1 failed only because named local constant arrays needed explicit unfolding in the final source execution rewrite. No model definition or input-domain restriction changed.

AspisSemanticPoseidonLeading.lean:12

```lean
theorem state_absorb_step (state absorption : Array aspis_core.field.QM31 16#usize)
    (s e : Usize) (hs : s.val<e.val) (he : e.val≤16)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : ∀ j, CanonQM31 (arrayAt absorption j)) :
    ∃ t b, t.val=s.val+1 ∧
      leading_pair_packed_loop.body absorption {start:=s,«end»:=e} state =
        .ok (.cont ({start:=t,«end»:=e},b)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val=s.val then
        absQM31 (arrayAt state j)+absQM31 (arrayAt absorption j) else absQM31 (arrayAt state j))
```

AspisSemanticPoseidonLeading.lean:36

```lean
theorem state_absorb_loop (state absorption : Array aspis_core.field.QM31 16#usize)
    (s e : Usize) (he : e.val ≤ 16)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hk : ∀ j, CanonQM31 (arrayAt absorption j)) :
    ∃ b, leading_pair_packed_loop {start:=s,«end»:=e} absorption state = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if s.val ≤ j.val ∧ j.val < e.val then
        (absQM31 (arrayAt state j)+absQM31 (arrayAt absorption j))
        else absQM31 (arrayAt state j))
```

AspisSemanticPoseidonLeading.lean:70

```lean
theorem state_leading_pair_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (openings : StateOnlyPoseidonOpenings)
    (hc : ∀ j, CanonQM31 (arrayAt openings.z j))
    (ha : ∀ j, CanonQM31 (arrayAt openings.xor12_z j)) :
    ∃ out, leading_pair_packed openings = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ g : Fin 4, absQM31 (arrayAt out g) =
        R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
          (fun k : Fin 4 => R0P.poseidonLeadingPair
            (fun j => absQM31 (arrayAt openings.z j))
            (fun j => absQM31 (arrayAt openings.xor12_z j))
            ⟨4*g.val+k.val,by have := g.isLt; have := k.isLt; omega⟩))
```

Validation: P2-SEM-r6-leading-2: exit 0, wall 0:03.32, peak RSS 4198768 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_absorb_step: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_absorb_loop: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_leading_pair_refines: propext,  Classical.choice,  Quot.sound,  core.array.Array.map
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonFullPair

Refine complete interpolated full Poseidon pair. Actual interpolated_full_pair_packed succeeds canonically and equals the four group packings of unchanged R0P.poseidonInterpolatedFullPair for arbitrary canonical state and low-selector arrays. Premises are only those canonical input domains and the unchanged named arrayMap contract. The three selected weights, all six source constant-column reads, column bounds, three-product interpolations and both rounds are discharged internally from compiled helper and literal-table theorems. No selector Booleanity, constant-table equality, source success or model-result premise is assumed. Attempt 1 fixed explicit canonical read indices and composed literal table equalities directly to avoid tactic-level index matching.

AspisSemanticPoseidonFullPair.lean:13

```lean
theorem state_interpolated_full_pair_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state low : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hl : ∀ j, CanonQM31 (arrayAt low j)) :
    ∃ out, interpolated_full_pair_packed state low = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ g : Fin 4, absQM31 (arrayAt out g) =
        R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
          (fun k : Fin 4 => R0P.poseidonInterpolatedFullPair
            (fun j => absQM31 (arrayAt state j)) (fun j => absQM31 (arrayAt low j))
            ⟨4*g.val+k.val,by have := g.isLt; have := k.isLt; omega⟩))
```

Validation: P2-SEM-r6-fullpair-2: exit 0, wall 0:06.00, peak RSS 4193332 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_interpolated_full_pair_refines: propext,  Classical.choice,  Quot.sound,  core.array.Array.map
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonInternalConstants

Prove exact internal-pair constant offsets and reads. Width-generic local source helpers discharge the wrapping subtraction, multiplication and addition at every row in the actual two-through-eight interpolation domain. Both emitted even and odd closures succeed and read the exact corresponding INTERNAL index. Their row-domain hypotheses are the named active interpolation rows and must be discharged by the ordered ROWS map. No canonicality, platform-width or external contract premise is needed. Attempt 1 fixed only the final congruence composition by naming the bounded index equality explicitly.

AspisSemanticPoseidonInternalConstants.lean:11

```lean
theorem state_internal_constant_offsets (r : Usize) (hr0 : 2≤r.val) (hr1 : r.val<9) :
    (Usize.wrapping_sub r 2#usize).val=r.val-2 ∧
    (Usize.wrapping_mul 2#usize (Usize.wrapping_sub r 2#usize)).val=2*(r.val-2) ∧
    (Usize.wrapping_add (Usize.wrapping_mul 2#usize (Usize.wrapping_sub r 2#usize)) 1#usize).val=2*(r.val-2)+1
```

AspisSemanticPoseidonInternalConstants.lean:35

```lean
theorem state_internal_even_closure (r : Usize) (hr0 : 2≤r.val) (hr1 : r.val<9) :
    interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut () r =
      .ok (arrayAt aspis_statement.poseidon2.INTERNAL ⟨2*(r.val-2),by scalar_tac⟩,())
```

AspisSemanticPoseidonInternalConstants.lean:48

```lean
theorem state_internal_odd_closure (r : Usize) (hr0 : 2≤r.val) (hr1 : r.val<9) :
    interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut () r =
      .ok (arrayAt aspis_statement.poseidon2.INTERNAL ⟨2*(r.val-2)+1,by scalar_tac⟩,())
```

Validation: P2-SEM-r6-internalconstants-2: exit 0, wall 0:04.49, peak RSS 4185900 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_internal_constant_offsets: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_internal_even_closure: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_internal_odd_closure: propext, Classical.choice, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonInternalMaps

Prove actual internal-pair ordered maps. All three actual Array.map calls over ROWS succeed and return exactly the seven source weights and the even and odd INTERNAL constants in source order. No canonicality or row-domain premise remains: the literal ROWS array discharges each closure bound and its no-wrap offsets internally. Only the unchanged named arrayMap contract is assumed. These are local source-helper refinements, before the seven-product dot and round composition; no native dot output or model equation is assumed.

AspisSemanticPoseidonInternalMaps.lean:11

```lean
theorem state_internal_weights_map (contract : AspisContracts.CoreArraySliceOps.arrayMap) (low : Array aspis_core.field.QM31 16#usize) :
    core.array.Array.map interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      interpolated_internal_pair.ROWS low = .ok (Array.make 7#usize [arrayAt low ⟨2,by scalar_tac⟩,arrayAt low ⟨3,by scalar_tac⟩,arrayAt low ⟨4,by scalar_tac⟩,arrayAt low ⟨5,by scalar_tac⟩,arrayAt low ⟨6,by scalar_tac⟩,arrayAt low ⟨7,by scalar_tac⟩,arrayAt low ⟨8,by scalar_tac⟩])
```

AspisSemanticPoseidonInternalMaps.lean:46

```lean
theorem state_internal_even_map (contract : AspisContracts.CoreArraySliceOps.arrayMap) :
    core.array.Array.map interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31
      interpolated_internal_pair.ROWS () = .ok (Array.make 7#usize [arrayAt aspis_statement.poseidon2.INTERNAL ⟨0,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨2,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨4,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨6,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨8,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨10,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨12,by scalar_tac⟩])
```

AspisSemanticPoseidonInternalMaps.lean:81

```lean
theorem state_internal_odd_map (contract : AspisContracts.CoreArraySliceOps.arrayMap) :
    core.array.Array.map interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31
      interpolated_internal_pair.ROWS () = .ok (Array.make 7#usize [arrayAt aspis_statement.poseidon2.INTERNAL ⟨1,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨3,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨5,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨7,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨9,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨11,by scalar_tac⟩,arrayAt aspis_statement.poseidon2.INTERNAL ⟨13,by scalar_tac⟩])
```

Validation: P2-SEM-r6-internalmaps-1: exit 0, wall 0:05.60, peak RSS 4183520 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_internal_weights_map: propext,  Classical.choice,  Quot.sound,  core.array.Array.map
AspisRefine.Semantic.state_internal_even_map: propext,  Classical.choice,  Quot.sound,  core.array.Array.map
AspisRefine.Semantic.state_internal_odd_map: propext,  Classical.choice,  Quot.sound,  core.array.Array.map
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Internal-pair resource review

P2-SEM-r6-internalpair-1 failed with Lean kernel excessive-memory consumption
under unchanged -M7000 and 8 GiB/no-swap cgroup caps. Exit 1, wall 59.87s,
peak RSS 7,168,800 KiB, swap 0; full receipt in ROUND6-COMPILES.json.
It also reported two missing literal-Usize length bounds. This is not a
compiled result and was not imported or committed. The monolithic proof
combined both seven-term dots, source/native index conversions and both
rounds, with simplification of the folded source expressions in one declaration.
Replacement: model-only symbolic fold lemmas over Fin 16, separate even/odd
source interpolation declarations, and then a small pair composition.
No unchanged rerun, cap increase or source/model change is authorized or used.

Status: target not yet established.

P2-SEM-r6-internalsum-1 isolated the excessive reduction to the symbolic
seven-term fold proof: even without source indices, broad simp under the
applied reducible literal model table caused kernel excessive-memory failures
(exit 1, wall 108.25s, peak RSS 7,168,660 KiB, swap 0). No cgroup cap was raised.
A read-only RSS review identified the lane Lean PID at 6,882,184 KiB; by the
time the narrowly checked stop command ran, it had already exited, so no
signal was sent. Replacement proves the fold on seven arbitrary values,
keeps the literal model table locally opaque, and instantiates the generic
lemma. This prevents any literal-field reduction in the fold proof.

## Compiled AspisSemanticSevenFold

Prove ordered fold on seven arbitrary values. Generic model algebra over the standard AddZeroClass interface, instantiated later by the unchanged exact tower. It contains no literal field constants, source indices, source execution assumption or new trust boundary. Seven fixed list entries are normalized once and the remaining small Fin numeral equality is reflexive. Attempt 1 left that final equality unsolved; attempt 2 adds the explicit reflexivity step. This helper is the symbolic replacement for the resource-heavy internal-pair fold reduction.

AspisSemanticSevenFold.lean:6

```lean
theorem state_seven_fold {K : Type} [AddZeroClass K] (f : Fin 7 → K) :
    f 0+f 1+f 2+f 3+f 4+f 5+f 6 = (List.ofFn f).foldl (·+·) 0
```

Validation: P2-SEM-r6-sevenfold-2: exit 0, wall 0:04.39, peak RSS 3941848 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_seven_fold: propext, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonInternalSum

Prove model internal interpolation fold identities symbolically. Both unchanged model constant sequences equal the exact ordered seven-term sums, for arbitrary model low values, with no hypotheses. The proof applies the compiled generic fold lemma with an explicit function; the literal model table stays locally opaque. No literal field constant is evaluated. This replaces the failed memory-heavy attempt 1; attempt 2 reduced peak RSS to 4161492 KiB but left the private Fin equality unsolved and timed out at inference of an implicit fold function. The generic lemma and explicit function avoid that inference. No cap or heartbeat limit was raised.

AspisSemanticPoseidonInternalSum.lean:9

```lean
theorem state_internal_even_sum_model (low : Fin 16 → QM31Exact) :
    low 2 * R0P.poseidonInternalConstants 0 +
      low 3 * R0P.poseidonInternalConstants 2 +
      low 4 * R0P.poseidonInternalConstants 4 +
      low 5 * R0P.poseidonInternalConstants 6 +
      low 6 * R0P.poseidonInternalConstants 8 +
      low 7 * R0P.poseidonInternalConstants 10 +
      low 8 * R0P.poseidonInternalConstants 12 =
      (List.ofFn (fun i : Fin 7 => low ⟨i.val+2,by omega⟩ *
        R0P.poseidonInternalConstants ⟨2*i.val+0,by omega⟩)).foldl (·+·) 0
```

AspisSemanticPoseidonInternalSum.lean:23

```lean
theorem state_internal_odd_sum_model (low : Fin 16 → QM31Exact) :
    low 2 * R0P.poseidonInternalConstants 1 +
      low 3 * R0P.poseidonInternalConstants 3 +
      low 4 * R0P.poseidonInternalConstants 5 +
      low 5 * R0P.poseidonInternalConstants 7 +
      low 6 * R0P.poseidonInternalConstants 9 +
      low 7 * R0P.poseidonInternalConstants 11 +
      low 8 * R0P.poseidonInternalConstants 13 =
      (List.ofFn (fun i : Fin 7 => low ⟨i.val+2,by omega⟩ *
        R0P.poseidonInternalConstants ⟨2*i.val+1,by omega⟩)).foldl (·+·) 0
```

Validation: P2-SEM-r6-internalsum-3: exit 0, wall 0:04.92, peak RSS 4172072 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_internal_even_sum_model: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_internal_odd_sum_model: propext, Classical.choice, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonInternalVectors

Prove canonical internal interpolation source vectors. The shared vector definitions name exactly the seven previously proved source map outputs. Canonical low inputs imply all seven selected source weights are canonical; both literal constant vectors are canonical without hypotheses, by the compiled table bounds. These local source-data helpers contain no output equation or assumed source execution and share fixed native index proofs across the separate dot refinements. The definitions do not change the model or emission.

AspisSemanticPoseidonInternalVectors.lean:18

```lean
theorem state_internal_weights_canon (low : Array aspis_core.field.QM31 16#usize)
    (hl : ∀ j, CanonQM31 (arrayAt low j)) :
    ∀ w ∈ (stateInternalWeights low).val, CanonQM31 w
```

AspisSemanticPoseidonInternalVectors.lean:26

```lean
theorem state_internal_even_canon : ∀ v ∈ stateInternalEven.val, CanonM31 v
```

AspisSemanticPoseidonInternalVectors.lean:32

```lean
theorem state_internal_odd_canon : ∀ v ∈ stateInternalOdd.val, CanonM31 v
```

Validation: P2-SEM-r6-internalvectors-1: exit 0, wall 0:09.71, peak RSS 4183416 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_internal_weights_canon: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_internal_even_canon: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_internal_odd_canon: propext, Classical.choice, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonInternalEven

Refine actual even internal interpolation separately. The actual seven-term qm31_m31_dot succeeds canonically and equals the exact even-constant model fold, under canonical low inputs only. Canonical vector membership, seven-term accumulator bounds, literal table equality and model fold equality are all discharged using named compiled lemmas. No dot-success or model-result hypothesis is assumed and no external contract is needed by this dot declaration. This is the resource-safe replacement for the corresponding part of the failed monolithic pair proof. Attempt 1 was a calc-layout syntax failure; attempt 2 compiles without raising caps or heartbeat limits.

AspisSemanticPoseidonInternalEven.lean:13

```lean
theorem state_internal_even_refines (low : Array aspis_core.field.QM31 16#usize)
    (hl : ∀ j, CanonQM31 (arrayAt low j)) :
    ∃ out, aspis_core.field.qm31_m31_dot (stateInternalWeights low).to_slice stateInternalEven.to_slice = .ok out ∧
      CanonQM31 out ∧ absQM31 out =
      (List.ofFn (fun i : Fin 7 => (fun j : Fin 16 => absQM31 (arrayAt low j)) ⟨i.val+2,by omega⟩ *
        R0P.poseidonInternalConstants ⟨2*i.val+0,by omega⟩)).foldl (·+·) 0
```

Validation: P2-SEM-r6-internaleven-2: exit 0, wall 0:05.41, peak RSS 4183480 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_internal_even_refines: propext, Classical.choice, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonInternalOdd

Refine actual odd internal interpolation separately. The actual seven-term qm31_m31_dot succeeds canonically and equals the exact odd-constant model fold, under canonical low inputs only. Canonical membership, seven-term accumulator bounds, literal constant correspondence and ordered model fold identity are discharged through the compiled vector, dot, constant and generic-fold lemmas. No source-success, model-result, platform-width or external contract hypothesis is used. This completes the second dot component of the restructured internal-pair proof.

AspisSemanticPoseidonInternalOdd.lean:13

```lean
theorem state_internal_odd_refines (low : Array aspis_core.field.QM31 16#usize)
    (hl : ∀ j, CanonQM31 (arrayAt low j)) :
    ∃ out, aspis_core.field.qm31_m31_dot (stateInternalWeights low).to_slice stateInternalOdd.to_slice = .ok out ∧
      CanonQM31 out ∧ absQM31 out =
      (List.ofFn (fun i : Fin 7 => (fun j : Fin 16 => absQM31 (arrayAt low j)) ⟨i.val+2,by omega⟩ *
        R0P.poseidonInternalConstants ⟨2*i.val+1,by omega⟩)).foldl (·+·) 0
```

Validation: P2-SEM-r6-internalodd-1: exit 0, wall 0:07.03, peak RSS 4183376 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_internal_odd_refines: propext, Classical.choice, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonInternalPair

Refine complete interpolated internal Poseidon pair. Actual interpolated_internal_pair succeeds canonically and equals unchanged R0P.poseidonInterpolatedInternalPair for arbitrary canonical state and low-selector arrays. The only library premise is the unchanged named arrayMap contract; all row maps, wrapping offsets, seven-term scalar dots, constant transcriptions, interpolation sums and both internal rounds are discharged by compiled predecessors. No selector Booleanity, dot success, model equation or width premise is assumed. This small composition replaces the recorded memory-heavy monolithic attempt 1, using separate cached even and odd interpolation theorems and opaque symbolic model folds at the same resource cap.

AspisSemanticPoseidonInternalPair.lean:13

```lean
theorem state_interpolated_internal_pair_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (state low : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) (hl : ∀ j, CanonQM31 (arrayAt low j)) :
    ∃ out, interpolated_internal_pair state low = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 16, absQM31 (arrayAt out j) =
        R0P.poseidonInterpolatedInternalPair (fun k => absQM31 (arrayAt state k))
          (fun k => absQM31 (arrayAt low k)) j)
```

Validation: P2-SEM-r6-internalpair-2: exit 0, wall 0:04.61, peak RSS 4178384 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_interpolated_internal_pair_refines: propext,  Classical.choice,  Quot.sound,  core.array.Array.map
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonGroupSlice

Prove projected-oracle group slices and packing. Local source helpers establish exact no-wrap start and endpoint addresses, actual range-index success with exactly the four addressed source words, and actual qm31_pack_base4 success with canonical output equal to the existing model packing formula. The active group less than four is the exact from_fn caller domain; canonical array inputs are needed only by packing. All slice-length and packing-prefix domains are discharged internally, on either supported word width. No width or external contract hypothesis is used. Attempt 1 fixed a local inhabited instance and replaced a dependent getElem rewrite by equality of option reads.

AspisSemanticPoseidonGroupSlice.lean:18

```lean
theorem state_group_slice_end (g : Usize) (hg : g.val<4) :
    (Usize.wrapping_add (Usize.wrapping_mul 4#usize g) 4#usize).val = 4*g.val+4
```

AspisSemanticPoseidonGroupSlice.lean:30

```lean
theorem state_group_slice (a : Array aspis_core.field.QM31 16#usize) (g : Usize) (hg : g.val<4) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice aspis_core.field.QM31)) a
        {start:=Usize.wrapping_mul 4#usize g,
         «end»:=Usize.wrapping_add (Usize.wrapping_mul 4#usize g) 4#usize} = .ok s ∧
      s.val = List.ofFn (fun k : Fin 4 => arrayAt a ⟨4*g.val+k.val,by have := k.isLt; scalar_tac⟩)
```

AspisSemanticPoseidonGroupSlice.lean:63

```lean
theorem state_group_pack_refines (a : Array aspis_core.field.QM31 16#usize) (g : Usize) (hg : g.val<4)
    (hc : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ s out, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice aspis_core.field.QM31)) a
        {start:=Usize.wrapping_mul 4#usize g,
         «end»:=Usize.wrapping_add (Usize.wrapping_mul 4#usize g) 4#usize} = .ok s ∧
      aspis_core.field.qm31_pack_base4 s = .ok out ∧ CanonQM31 out ∧
      absQM31 out = R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (fun k : Fin 4 => absQM31 (arrayAt a ⟨4*g.val+k.val,by have := k.isLt; scalar_tac⟩))
```

Validation: P2-SEM-r6-groupslice-2: exit 0, wall 0:06.68, peak RSS 4188608 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_group_slice_end: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_group_slice: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_group_pack_refines: propext, Classical.choice, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonOracleOutput

Refine final projected-oracle cells and output array. The actual closure and four-cell from_fn construct canonical outputs equal to the literal three-branch weighted source-array expression. Premises are canonical successor, internal, leading and full arrays, plus the four PreparedInv channel invariants for the captured multipliers. PreparedInv is the already proved P0-ABS round-four representation invariant containing only canonical channels and residue identities, not an execution or oracle conclusion; the upcoming constructor composition must discharge every instance using prepared_new_invariant. All slice, group, pack, subtraction and three-product dot domains are discharged internally, with no external contract used here. These helpers do not assume or establish round-array model identities. Attempt 1 fixed callback indentation, the explicit result-array type, capture unfolding and the literal output-index bound.

AspisSemanticPoseidonOracleOutput.lean:26

```lean
theorem state_oracle_output_cell (openings : StateOnlyPoseidonOpenings)
    (internal : Array aspis_core.field.QM31 16#usize)
    (leading full : Array aspis_core.field.QM31 4#usize)
    (block w0 w1 w2 : aspis_core.field.QM31)
    (pb p0 p1 p2 : aspis_core.field.PreparedQm31Multiplier)
    (hpb : PreparedInv pb block) (hp0 : PreparedInv p0 w0)
    (hp1 : PreparedInv p1 w1) (hp2 : PreparedInv p2 w2)
    (hs : ∀ j, CanonQM31 (arrayAt openings.succ_z j))
    (hi : ∀ j, CanonQM31 (arrayAt internal j))
    (hl : ∀ j, CanonQM31 (arrayAt leading j)) (hf : ∀ j, CanonQM31 (arrayAt full j))
    (g : Usize) (hg : g.val<4) :
    ∃ out, evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        (openings,internal,pb,Array.make 3#usize [p0,p1,p2],leading,full) g =
        .ok (out,(openings,internal,pb,Array.make 3#usize [p0,p1,p2],leading,full)) ∧
      CanonQM31 out ∧ absQM31 out = stateOracleValue openings internal leading full block w0 w1 w2 ⟨g.val,hg⟩
```

AspisSemanticPoseidonOracleOutput.lean:69

```lean
theorem state_oracle_output_array (openings : StateOnlyPoseidonOpenings)
    (internal : Array aspis_core.field.QM31 16#usize)
    (leading full : Array aspis_core.field.QM31 4#usize)
    (block w0 w1 w2 : aspis_core.field.QM31)
    (pb p0 p1 p2 : aspis_core.field.PreparedQm31Multiplier)
    (hpb : PreparedInv pb block) (hp0 : PreparedInv p0 w0)
    (hp1 : PreparedInv p1 w1) (hp2 : PreparedInv p2 w2)
    (hs : ∀ j, CanonQM31 (arrayAt openings.succ_z j))
    (hi : ∀ j, CanonQM31 (arrayAt internal j))
    (hl : ∀ j, CanonQM31 (arrayAt leading j)) (hf : ∀ j, CanonQM31 (arrayAt full j)) :
    ∃ out : Array aspis_core.field.QM31 4#usize, core.array.from_fn 4#usize
        evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        (openings,internal,pb,Array.make 3#usize [p0,p1,p2],leading,full) = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ g : Fin 4, absQM31 (arrayAt out g)=stateOracleValue openings internal leading full block w0 w1 w2 g)
```

Validation: P2-SEM-r6-oracleoutput-2: exit 0, wall 0:24.27, peak RSS 4191892 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_oracle_output_cell: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.state_oracle_output_array: propext, Classical.choice, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonOracleProjection

Prove exact symbolic projection of the model Poseidon residual. Generic field algebra proves the literal i/u packing of unchanged R0P.poseidonScalarResidual equals its ordered three-branch packed expression. All model round functions and the literal internal table stay opaque. The only algebraic context is the standard Field instance; there is no source execution, round equation, selector Booleanity, basis or oracle premise. This is a model algebra theorem, not by itself a source refinement.

AspisSemanticPoseidonOracleProjection.lean:8

```lean
theorem state_oracle_projection_algebra {K : Type} [Field K] (i u : K)
    (o : R0P.Openings K) (block : K) (low : Fin 16 → K) (g : Fin 4) :
    R0P.poseidonPackingFormula i u (fun k : Fin 4 => R0P.poseidonScalarResidual o block low
      ⟨4*g.val+k.val,by omega⟩) =
    let atGroup := fun (v : Fin 16 → K) (k : Fin 4) => v ⟨4*g.val+k.val,by omega⟩
    let fullLow := ([1,9,10] : List (Fin 16)).foldl (fun sum row => sum+low row) 0
    let internalLow := (List.ofFn (fun j : Fin 7 => low ⟨j.val+2,by omega⟩)).foldl (·+·) 0
    block * (low 0 * (R0P.poseidonPackingFormula i u (atGroup o.succ) -
      R0P.poseidonPackingFormula i u (atGroup (R0P.poseidonLeadingPair o.z o.xor12))) +
      fullLow * (R0P.poseidonPackingFormula i u (atGroup o.succ) -
        R0P.poseidonPackingFormula i u (atGroup (R0P.poseidonInterpolatedFullPair o.z low))) +
      internalLow * (R0P.poseidonPackingFormula i u (atGroup o.succ) -
        R0P.poseidonPackingFormula i u (atGroup (R0P.poseidonInterpolatedInternalPair o.z low))))
```

Validation: P2-SEM-r6-oracleprojection-1: exit 0, wall 0:03.03, peak RSS 3438020 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_oracle_projection_algebra: propext, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticPoseidonOracle

Refine the whole pinned projected Poseidon oracle. The actual evaluate_state_only_poseidon_oracle_projected succeeds with canonical outputs equal, group by group, to the existing i/u packing formula applied to unchanged R0P.poseidonScalarResidual on the exact source opening abstractions, block and local selectors. The complete statement below retains only canonical z, successor, xor12 and local-selector arrays, canonical block, and the unchanged named arrayMap contract. All full/internal selector sums, three round-array model identities, native constructor successes, four PreparedInv states, actual ordered prepared map, exact slices, packing domains and final prepared dot/multiply are discharged internally. No source success, round result, prepared invariant, model residual equation, Boolean selector or platform-width premise remains. This proves projection equality; it does not prove componentwise scalar equivalence, freeze-item-7 kernels, composition_parts, terminal_parts, EquationEndpoint or hsem. Attempts 1–2 fixed map-case normalization, explicit fold-function conversion and final model-view matching; the final proof rewrites the named symbolic projection before substitution, keeping every round opaque. No memory cap or heartbeat limit was raised.

AspisSemanticPoseidonOracle.lean:23

```lean
theorem state_projected_poseidon_oracle_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (openings : StateOnlyPoseidonOpenings) (selectors : StateOnlyPoseidonSelectors)
    (hz : ∀ j, CanonQM31 (arrayAt openings.z j))
    (hs : ∀ j, CanonQM31 (arrayAt openings.succ_z j))
    (hx : ∀ j, CanonQM31 (arrayAt openings.xor12_z j))
    (hl : ∀ j, CanonQM31 (arrayAt selectors.local j)) (hb : CanonQM31 selectors.block) :
    ∃ out : Array aspis_core.field.QM31 4#usize,
      evaluate_state_only_poseidon_oracle_projected openings selectors = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ g : Fin 4, absQM31 (arrayAt out g) =
        R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
          (fun k : Fin 4 => R0P.poseidonScalarResidual (stateOnlyOpeningsModel openings)
            (absQM31 selectors.block) (fun j => absQM31 (arrayAt selectors.local j))
            ⟨4*g.val+k.val,by omega⟩))
```

Validation: P2-SEM-r6-oracle-3: exit 0, wall 0:25.33, peak RSS 4203532 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.state_projected_poseidon_oracle_refines: propext,  Classical.choice,  Quot.sound,  core.array.Array.map
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Compiled AspisSemanticAbsorptionKernel

Refine the optimized absorption kernel to the existing literal schedule model. Actual absorption_lanes_factored succeeds canonically and equals unchanged R0P.scheduleAbsorptionLiteral at every lane for arbitrary canonical low, fixed, chunk-two, chunk-eight, node coefficients and opened array. The three scale products, both intermediate coefficient additions and all prepared states are derived from actual constructors. No map contract, source success, prepared invariant or model-result premise remains in the complete kernel theorem. The local cell has only canonical opened values, the active lane bound and P0-ABS arithmetic channel invariants, all discharged by the full wrapper. This closes this optimized kernel, not schedule selector setup, the full semantic_packed array or freeze item 7 as a whole. Attempt 1 fixed only the final dependent source-index equality by composing it directly.

AspisSemanticAbsorptionKernel.lean:13

```lean
theorem absorption_cell_refines (opened : Array aspis_core.field.QM31 16#usize)
    (x0 x1 x2 : aspis_core.field.QM31) (p0 p1 p2 : aspis_core.field.PreparedQm31Multiplier)
    (hp0 : PreparedInv p0 x0) (hp1 : PreparedInv p1 x1) (hp2 : PreparedInv p2 x2)
    (hc : ∀ j, CanonQM31 (arrayAt opened j)) (i : Usize) (hi : i.val<16) :
    ∃ out, absorption_lanes_factored.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        (Array.make 3#usize [p0,p1,p2],opened) i = .ok (out,(Array.make 3#usize [p0,p1,p2],opened)) ∧
      CanonQM31 out ∧ absQM31 out =
        (if i.val<2 then absQM31 x0 else if i.val<8 then absQM31 x1 else absQM31 x2) *
          absQM31 (arrayAt opened ⟨i.val,by scalar_tac⟩)
```

AspisSemanticAbsorptionKernel.lean:62

```lean
theorem absorption_factored_refines (low fixed two eight nodes : aspis_core.field.QM31)
    (opened : Array aspis_core.field.QM31 16#usize)
    (hl : CanonQM31 low) (hf : CanonQM31 fixed) (ht : CanonQM31 two)
    (he : CanonQM31 eight) (hn : CanonQM31 nodes)
    (hc : ∀ j, CanonQM31 (arrayAt opened j)) :
    ∃ out : Array aspis_core.field.QM31 16#usize,
      absorption_lanes_factored low fixed two eight nodes opened = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 16, absQM31 (arrayAt out j) =
        R0P.scheduleAbsorptionLiteral (absQM31 low) (absQM31 fixed) (absQM31 two)
          (absQM31 eight) (absQM31 nodes) (fun k => absQM31 (arrayAt opened k)) j)
```

Validation: P2-SEM-r6-abskernel-2: exit 0, wall 0:06.49, peak RSS 4179588 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.absorption_cell_refines: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.absorption_factored_refines: propext, Classical.choice, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Scope correction from the pinned definitions

The round-1 inventory's statement that `path_lanes_factored` and
`occupancy_lanes_factored` are outside the root closure must not be used to
skip their caller obligations. The checked pinned Funs.lean (SHA256
7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3) defines
`semantic_packed` at line 18942 calling `add_path_lanes` and
`add_occupancy_lanes`. Their actual definitions at lines 18570 and 17862
call `path_lanes_factored` and `occupancy_lanes_factored`, respectively.
Thus a refinement of this whole `semantic_packed` function must cover those
calls (or separately prove them unreachable on its caller domain). No such
unreachability proof is supplied here. The older inventory is a static work
record, not a discharged source-reachability theorem. The remaining item-7
obligations include these called factored kernels. No emission or model changed.

## Compiled AspisSemanticScheduleVariant

Refine schedule variant selector setup. Actual initial_variant_selectors succeeds, preserves canonicality of all four returned coefficients, and equals unchanged R0P.scheduleVariantSelectors under the existing absVariant projection, in both PrivateTransfer and Withdrawal cases. Only the three canonical source high-selector inputs are premises; native additions and literal zero values are discharged with existing arithmetic theorems. No external contract, source success, model coefficient equation or amount-presence restriction is assumed. This closes the variant helper, not the full schedule selector setup or semantic_packed.

AspisSemanticScheduleVariant.lean:9

```lean
theorem initial_variant_selectors_refines (variant : CompiledVariant)
    (h27 h28 h29 : aspis_core.field.QM31)
    (hc27 : CanonQM31 h27) (hc28 : CanonQM31 h28) (hc29 : CanonQM31 h29) :
    ∃ a b c d : aspis_core.field.QM31,
      initial_variant_selectors variant h27 h28 h29 = .ok (a,b,c,d) ∧
      CanonQM31 a ∧ CanonQM31 b ∧ CanonQM31 c ∧ CanonQM31 d ∧
      (absQM31 a,absQM31 b,absQM31 c,absQM31 d) =
        R0P.scheduleVariantSelectors (absVariant variant) (absQM31 h27) (absQM31 h28) (absQM31 h29)
```

Validation: P2-SEM-r6-schedulevariant-1: exit 0, wall 0:04.73, peak RSS 3938360 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.initial_variant_selectors_refines: propext, Classical.choice, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is progress toward the projected oracle and hsem, not closure of those targets.

Status: target not yet established.

## Binding environment update discovered during final evidence collection

The final read of W/p0/sem/LEAD-NOTES.md supplied a new binding instruction:
R-BIND landed at future-version d8556ab09fa; next compiles must use
W/p0/sem/objs followed by lean_path_verifier_bind.txt, with bind objects ahead
of env/x6, after merging origin/future-version. Results compiled only against
the pre-correction objects must be replayed before landing. All round-6 results
through source head 02045518346 were compiled before this instruction was read.
They remain historical component proof evidence; they are not landing validation
against the corrected object closure. PREBIND-AUDIT.json identifies their exact
compiled statements, hashes, commands, caps, axioms and resources. The final
pre-update dependency check source-matched all 86 selected local imports. All
four pinned emission hashes still matched, and the lane footprint was
33,563,092 bytes. The next step is the mandated merge and corrected-environment
focused replay; no older receipt is relabeled as a corrected-environment run.

Status: target not yet established.

## Corrected-environment replay and final handoff

Merged origin/future-version db36a02f65f4b01dc18698834e3fd1507cce4c62 as
04db4dffe5a4d10d8a942ca2ff21d718c14740a1, as required by the new environment
note. All 27 round-6 Lean sources are byte-identical to the sources in the
pre-update audit. The selected affected closure was replayed in dependency
order: 49 individual module compiles, all exit 0, same 8 GiB/no-swap scopes,
-j1 -M7000 -DElab.async=false. Every launch checked HOLD. No package-wide
build or complete frozen-manifest replay was run. The environment change is
the reason for this replay; it is not an unchanged regression rerun.

Every corrected command uses exactly W/p0/sem/objs followed by the contents
of W/p0/lead/lean_path_verifier_bind.txt. The bind overlay precedes env and x6;
no direct dig/abs/codec object roots were prepended. BIND-PREFLIGHT.json
validates six corrected local predecessors against the source/receipt ledger
and 33 unchanged references against the merged sources. It records the 73
stale lane objects moved to lane quarantine and the four objects preserved
because the central corrected overlay references them. No shared object or
source tree was copied or modified. BIND-ORDER.json names the 49 exact targets.

statement text identical; carrier R0P.Public extended by three fields; the experiment's public parse now accepts exactly the deployed layout; the theorem is the corrected one, not the old one.

BIND-COMPILES.json contains every corrected compile's complete command,
source SHA256/revision, exit, wall time, peak RSS, swap, cgroup limits/events
and full axiom output. FINAL-AUDIT.json checks all 49 successful hashes and
the 129 audited public declarations, including the 58 new declarations in
27 round-6 source files; it preserves their full statements and lines. The
maximum corrected-replay RSS was 4,290,964 KiB; every swap count was zero.
All new source hashes match the committed files and all current local
transitive imports, including the nested contract module, source-match their
selected objects (88 modules, DEPENDENCIES.json). This reuses corrected and
unaffected compiled dependencies by reference, not a new coherent release
rebuild of the entire model. The final emission check again passed all four
user-specified hashes. Lane footprint including quarantine: 54,153,909 bytes.

Every successful axiom audit contains only propext, Classical.choice and
Quot.sound, with core.array.Array.map additionally present exactly under the
unchanged AspisContracts.CoreArraySliceOps.arrayMap contract (CoreArraySliceOps
HM-D). No new axiom, sorry/admit, native_decide, ofReduceBool, width axiom or
conclusion-carrying hypothesis was introduced. The retained monolithic failed
internal-pair draft is outside the import path at
W/p0/sem/quarantine/round6-internalpair-monolithic.lean and locally at
/tmp/p2-sem-round6-retained/AspisSemanticPoseidonInternalPair.monolithic.lean.
The named generic fold and split interpolation proofs are its permanent
replacement; neither the memory cap nor heartbeat limit was increased.

Established against the corrected environment: the three retained drafts;
complete packed external layer and full round; all literal constant joins;
complete leading, interpolated full and interpolated internal pairs; complete
evaluate_state_only_poseidon_oracle_projected against the unchanged packed
R0P.poseidonScalarResidual (AspisSemanticPoseidonOracle.lean:23). The oracle
theorem proves actual success and canonical outputs, with only canonical
input arrays/block and the named arrayMap contract. Prepared-state invariants,
all intermediate round identities, native source successes, array/slice
domains and wrapping bounds are discharged internally. This is projection
equality, not componentwise scalar equivalence or acceptance soundness.
Also established: the actual optimized absorption kernel against unchanged
R0P.scheduleAbsorptionLiteral (AspisSemanticAbsorptionKernel.lean:62), and
variant selector setup against unchanged R0P.scheduleVariantSelectors
(AspisSemanticScheduleVariant.lean:9); their complete theorems retain only
canonical arithmetic-domain inputs and no library contract.

Remaining proof obligations: the rest of freeze item 7 (full schedule setup,
called path/occupancy factored kernels, public digest selector tensor, windowed
copy patterns, tensor finish/endpoint accumulation, semantic packing), then
composition_parts and terminal_parts. The carried sem.claims, sem.extra,
sem.before_z1, sem.roots, sem.alpha and sem.z, EquationEndpoint and the exact
acceptance_join hsem form on Messages.transcript ... 40 are not proved here.
DigFact_guard is authorized only for tag = 2 ∧ Schedule ∧ ∃ i, Fields; it was
not used by these component theorems. No alternate/bare all-transcript
SemEndpoint theorem was introduced. No new model-domain counterexample was
established in this run.

Next concrete deliverable: refine the called occupancy/path factored kernels
and the remaining schedule/tensor setup to the existing model dictionaries,
with canonical source inputs and without assuming Booleanity or an inverse
equation that those residuals are meant to enforce. The blocking verification
work is those unproved source-to-model kernels and their consumers, not host
admission or the corrected environment; the required replay is complete.

Status: target not yet established.

## Compiled AspisSemanticOccupancyLoop

Refine the actual bounded occupancy digest loop. The offsets cover every wrapping site on both supported widths; the step and complete loop prove native success, canonical outputs, and exact pointwise overwrite semantics. Local helper PreparedInv is the established arithmetic representation invariant, not a model residual premise; the complete occupancy caller must construct it. The canonical opened and initial-array conditions are source arithmetic-domain restrictions, with a range ending at most eight. The exhausted-range case is unchanged source behavior. The failed focused attempts were proof elaboration issues (explicit tuple reduction and local-index normalization), not memory kills; BIND-COMPILES preserves all of them.

AspisSemanticOccupancyLoop.lean:12

```lean
theorem occupancy_offsets (s : Usize) (hs : s.val<8) :
    (Usize.wrapping_add 2#usize s).val=2+s.val ∧
    (Usize.wrapping_add 3#usize s).val=3+s.val
```

AspisSemanticOccupancyLoop.lean:26

```lean
theorem occupancy_loop_step (opened : Array aspis_core.field.QM31 16#usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (x : aspis_core.field.QM31)
    (a : Array aspis_core.field.QM31 12#usize) (s e : Usize)
    (hp : PreparedInv p x) (hc : ∀ j, CanonQM31 (arrayAt opened j))
    (ca : ∀ j, CanonQM31 (arrayAt a j)) (hs : s.val<e.val) (he : e.val≤8) :
    ∃ t b, t.val=s.val+1 ∧
      occupancy_lanes_factored_loop.body opened p {start:=s,«end»:=e} a =
        .ok (.cont ({start:=t,«end»:=e},b)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val=3+s.val then
        absQM31 x * absQM31 (arrayAt opened ⟨j.val-1,by have := j.isLt; scalar_tac⟩)
        else absQM31 (arrayAt a j))
```

AspisSemanticOccupancyLoop.lean:63

```lean
theorem occupancy_loop_refines (opened : Array aspis_core.field.QM31 16#usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (x : aspis_core.field.QM31)
    (a : Array aspis_core.field.QM31 12#usize) (s e : Usize)
    (hp : PreparedInv p x) (hc : ∀ j, CanonQM31 (arrayAt opened j))
    (ca : ∀ j, CanonQM31 (arrayAt a j)) (he : e.val≤8) :
    ∃ b, occupancy_lanes_factored_loop {start:=s,«end»:=e} opened p a = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if s.val+3≤j.val ∧ j.val<e.val+3 then
        absQM31 x * absQM31 (arrayAt opened ⟨j.val-1,by have := j.isLt; scalar_tac⟩)
        else absQM31 (arrayAt a j))
```

Validation: P2-SEM-r6-occupancyloop-13: exit 0, wall 0:02.16, peak RSS 4195804 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-BIND-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.occupancy_offsets: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.occupancy_loop_step: propext, Classical.choice, Quot.sound
AspisRefine.Semantic.occupancy_loop_refines: propext, Classical.choice, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. Every PreparedInv displayed in a local helper is the previously proved arithmetic representation invariant, and must be discharged by the complete caller theorem. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is an additional corrected-environment source-helper refinement toward freeze item 7 and hsem; the already compiled projected oracle remains unchanged.

Status: target not yet established.

## Compiled AspisSemanticPathKernel

Refine the complete called factored path kernel to R0P.pathLanes. This source-to-model refinement proves success, canonicality, and the exact ordered seventeen-lane literal list. Its only premises are canonical selector and canonical z and successor arrays; xor12 is carried but not read by this helper. No Boolean opening condition, inverse equation, external contract, or PreparedInv premise is retained. All seven RATE-plus-offset wrapping additions are proved exact on both supported machine widths. The output size seventeen uses an explicitly proved scalar bound. The failed focused attempts and source replacements are retained in BIND-COMPILES; finite list normalization replaces the initial large-context elaboration and no resource limit was raised.

AspisSemanticPathKernel.lean:13

```lean
theorem path_factored_refines (selector : aspis_core.field.QM31)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (hs : CanonQM31 selector)
    (hz : ∀ j, CanonQM31 (arrayAt o.z j))
    (hu : ∀ j, CanonQM31 (arrayAt o.succ_z j)) :
    ∃ out : Array aspis_core.field.QM31 (Usize.ofNat 17 (by scalar_tac)),
      path_lanes_factored selector o = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      List.ofFn (fun j : Fin 17 => absQM31 (arrayAt out j)) =
        R0P.pathLanes (absQM31 selector)
          ⟨(fun j => absQM31 (arrayAt o.z j)),
            (fun j => absQM31 (arrayAt o.succ_z j)),
            (fun j => absQM31 (arrayAt o.xor12_z j))⟩
```

Validation: P2-SEM-r6-path-15: exit 0, wall 0:07.80, peak RSS 4240364 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-BIND-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.path_factored_refines: propext, Classical.choice, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. Every PreparedInv displayed in a local helper is the previously proved arithmetic representation invariant, and must be discharged by the complete caller theorem. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is an additional corrected-environment source-helper refinement toward freeze item 7 and hsem; the already compiled projected oracle remains unchanged.

Status: target not yet established.

## Compiled AspisSemanticOccupancyKernel

Refine the complete called factored occupancy kernel to the literal model. This source-to-model theorem proves actual success, canonical output values, and equality of the ordered twelve-lane result with unchanged R0P.occupancyLanesLiteral. Its only hypotheses are canonical input and output selectors, canonical expected M31 value, and canonical opened array. It constructs and discharges PreparedInv internally. It does not assume Booleanity of the occupied opening or any inverse equation. The expected M31 value is embedded in the existing tower in c0.a order. The complete digest loop is consumed through occupancy_loop_refines; no large native reduction or resource-limit change is used.

AspisSemanticOccupancyKernel.lean:13

```lean
theorem occupancy_factored_refines (input output : aspis_core.field.QM31)
    (expected : aspis_core.field.M31) (opened : Array aspis_core.field.QM31 16#usize)
    (hi : CanonQM31 input) (ho : CanonQM31 output) (he : CanonM31 expected)
    (hc : ∀ j, CanonQM31 (arrayAt opened j)) :
    ∃ out : Array aspis_core.field.QM31 12#usize,
      occupancy_lanes_factored input output expected opened = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      List.ofFn (fun j : Fin 12 => absQM31 (arrayAt out j)) =
        R0P.occupancyLanesLiteral (absQM31 input) (absQM31 output)
          ((⟨⟨absM31 expected,0⟩,0⟩ : QM31Exact))
          (fun j => absQM31 (arrayAt opened j))
```

Validation: P2-SEM-r6-occupancy-4: exit 0, wall 0:09.00, peak RSS 4199104 KiB, swap 0. Exact command, source hash/revision, HOLD/admission and capped-scope receipts are in ROUND6-BIND-COMPILES.json. Focused compile only; source-matched dependencies reused by reference.

Axioms audit:

```text
AspisRefine.Semantic.occupancy_factored_refines: propext, Classical.choice, Quot.sound
```

Any core.array.Array.map above is the pinned external, CoreArraySliceOps HM-D, used under the unchanged explicit ordered FnMut map contract. Every PreparedInv displayed in a local helper is the previously proved arithmetic representation invariant, and must be discharged by the complete caller theorem. All displayed input-domain hypotheses are recorded in the full statements above; no width, source-success or assumed model-result premise is introduced. This is an additional corrected-environment source-helper refinement toward freeze item 7 and hsem; the already compiled projected oracle remains unchanged.

Status: target not yet established.

## Additional called kernels after the corrected replay

The three additional sources committed at 73ca406ba35, 6ee839141a1 and
8e67be6c44f close the called factored path and occupancy arithmetic kernels.
Their exact full statements, input domains, line references and successful
axiom output appear above. They are source-helper refinements of actual
emitted functions, not acceptance or EquationEndpoint theorems. In particular,
path_factored_refines equals R0P.pathLanes on the ordered seventeen-lane result;
occupancy_factored_refines equals R0P.occupancyLanesLiteral on all twelve lanes.
Both prove source success and canonicality. No Booleanity or inverse equation
is assumed. PreparedInv occurs only in the independently proved occupancy
loop helpers and is constructed/discharged by the complete occupancy theorem.
The new top kernel theorems retain no external contract. Wrapping addresses
are bounded symbolically on both supported widths; no PlatformWord64 premise
or width axiom is introduced. The model and pinned emission were not edited.

These are three additional focused successful compiles, not a repeat of the
49-module replay. BIND-COMPILES.json preserves all intervening failed local
attempts and their exact source hashes, commands, exits, resources and logs.
The occupancy step replacement explicitly reduces the emitted tuple matcher
and normalizes its local Fin address before applying the arithmetic theorem.
The path replacement precomputes address facts, proves canonicality at each
update, then normalizes the small finite lane list before scalar algebra.
The size-seventeen source literal has an explicit scalar bound. No memory or
heartbeat cap was raised. Successful commands all use sem/objs followed by
lean_path_verifier_bind.txt, check HOLD, and run one capped scope at a time.

FINAL-AUDIT.json now audits the 49 replayed modules plus these three additions:
52 modules, 134 public declarations, 30 new round-six sources and 63 new public
declarations. All successful new helper audits use only propext,
Classical.choice and Quot.sound. The previously recorded arrayMap contract
and its pinned external remain the only additional trust item in the oracle
closure. The maximum RSS over successful corrected checks remains
4,290,964 KiB, and every swap count is zero. DEPENDENCIES.json now checks all
91 selected local imports against their corrected source/object references.
CLOSING-CHECK.json rechecks all four pinned emission hashes and records the
57,110,684-byte lane footprint, including quarantine. The source head for
these closing checks is 8e67be6c44f. Reused shared model dependencies are not
represented as newly rebuilt. No complete frozen-manifest replay was run.

Updated remaining work: full schedule selector setup; the consumers
add_path_lanes and add_occupancy_lanes, including add_preweighted; public
digest selector tensor; windowed copy patterns; tensor finish and endpoint
accumulation; semantic packing; composition_parts and terminal_parts. The
carried fields, EquationEndpoint, and acceptance_join's exact hsem on
Messages.transcript ... 40 remain unproved. DigFact_guard remains the
explicitly authorized pending Guard shape and was not used here. There is
no new model-domain counterexample. The next concrete deliverable is the
bounded add_preweighted accumulation bridge, consuming the already proved
path/occupancy literal lists and existing packing theorem, followed by the
remaining schedule/tensor consumers. Host admission is not the remaining
blocker; those source-to-model obligations are.

Status: target not yet established.
