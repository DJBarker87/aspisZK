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
