import Never38m
import Reach38k
import Pin3FoldNew
import Pin3FoldFullColumns
import Pin3FoldCallerShape

noncomputable section
open scoped BigOperators

namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_prover.state_only_hiding
open I2

set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-- Non-vacuity witness for `host_sumcheck.Folded.new built.columns` under the exact
`build_with_material` hypothesis already present in `entry_sumcheck_corollary38` and
`checks_never_fire38` (no extra hypotheses). -/
theorem folded_new_ok_of_built
    (platform : I1.PlatformWord64) (asSlice : StdVecAsSliceQM31Adopted16Nov)
    {H T1 : Type} (dg : aspis_core.digest.Digest32 H) (ci : host_semantic.Commitments T1)
    (pub : r0.Public) (compiled : I1.Compilation)
    (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d g h1_padding : Array aspis_core.field.QM31 1024#usize) (commitments : T1) (hash : H)
    (variant : transport.Variant) (built : host_semantic.BuiltSemantics H) (commitments' : T1)
    (hbm : host_semantic.build_with_material dg ci pub compiled noised mask_only d g h1_padding commitments hash variant
      = ok (core.result.Result.Ok built, commitments')) :
    host_sumcheck.full_columns built.columns = ok true ∧
      ∃ tables0, host_sumcheck.Folded.new built.columns = ok tables0 := by
  obtain ⟨c1, _, _, _, _, h1, hfrom, _, _, _, _, _, _, _, _, hsem, _⟩ :=
    material_wire34 platform asSlice dg ci pub compiled noised mask_only d g h1_padding commitments hash variant built commitments' hbm
  obtain ⟨c1n, hfromn, hnc⟩ :=
    material_nc36 dg ci pub compiled noised mask_only d g h1_padding commitments hash variant built commitments' hbm
  have hce : c1n = c1 := Result.ok_injective (hfromn.symm.trans hfrom)
  rw [hce] at hnc
  obtain ⟨cols, hsem', hshape⟩ := Pin3Fold.caller_semantic_columns_shape c1 h1 g d hnc
  have hcolseq : cols = built.columns := Result.ok_injective (hsem'.symm.trans hsem)
  rw [hcolseq] at hshape
  refine ⟨Pin3Fold.full_columns_true built.columns hshape, ?_⟩
  obtain ⟨tables0, hnew, _⟩ := Pin3Fold.folded_new_spec built.columns hshape
  exact ⟨tables0, hnew⟩

/-- Companion to `I3.entry_sumcheck_corollary38`: the `Folded.new built.columns = ok tables0`
guard is discharged existentially under the exact same hypotheses. -/
theorem entry_sumcheck_corollary38_exists (platform : I1.PlatformWord64) (takeRow : StdMemTakeVecQM31ReturnsOld) (contents : StdVecReserveContents)
    (sortRow : StdSortUnstableU16Adopted16Nov) (dedupRow : StdVecDedupU16Adopted16Nov)
    (trailing : StdU16TrailingZerosAdopted16Nov) (asSlice : StdVecAsSliceQM31Adopted16Nov)
    (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31) (optU32 : I1.StdOptionEqU32) (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver) (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (mapRowG : MapRows35S7) (cloneRow : StdRangeCloneUsize19)
    {H C T2 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2)
    (pub : r0.Public) (compiled : I1.Compilation) (variant : transport.Variant) (hash : H)
    (hspend : SpendInputPair28 pub compiled)
    (sp : SemanticPublic) (hsp : r0.Public.semantic pub = ok sp)
    (noised_c1 noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (material : StateOnlyMaskMaterial) (applied : AppliedStateOnlyMasks)
    (d g h1p : Array aspis_core.field.QM31 1024#usize) (built : host_semantic.BuiltSemantics H) (commitments be' : prover.Backend H)
    (hcl : aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone compiled.semantic_c1 = ok noised_c1)
    (hap : apply_pool_v1_pair_forest_mask_material_v1 noised_c1 material = ok (core.result.Result.Ok applied, noised))
    (hpad : ∀ r, r < 1024 → CanonQM31 h1p.val[r]!)
    (hbm : host_semantic.build_with_material dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) pub compiled
      noised applied.mask_only_c1 d g h1p commitments hash variant = ok (core.result.Result.Ok built, be')) :
    ∃ (dc : Array aspis_core.field.QM31 1024#usize) (total q0 q1 q2 q3 s1 s2 : aspis_core.field.QM31)
      (tr : r1_wire.SemanticTranscript H) (out : alloc.vec.Vec U8),
      host_semantic.rows_mask_sum built.columns = ok total ∧
      transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy variant d = ok dc ∧
      host_semantic.side_fold dc 0#usize = ok q0 ∧ aspis_core.field.QM31.mul_m31 q0 512#u32 = ok q1 ∧
      aspis_core.field.QM31.add total q1 = ok s1 ∧ host_semantic.side_fold dc 1#usize = ok q2 ∧
      aspis_core.field.QM31.mul_m31 q2 512#u32 = ok q3 ∧ aspis_core.field.QM31.add s1 q3 = ok s2 ∧
      (∀ base : Nat → QM31Exact,
        (∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp built.columns built.challenges (selectorLine
          (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val)
          (0#u32).val)).eval 0) +
        ∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp built.columns built.challenges (selectorLine
          (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val)
          (0#u32).val)).eval 1 = 0) ∧
      ((∃ tables0, host_sumcheck.Folded.new built.columns = ok tables0 ∧
          ∀ x, Relation.ReflTransGen
            (Pin3Redo.FoldStep dg (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) built.columns)
            (tr, out, (pub, built.challenges, built.challenges.eta, dc), tables0,
              Array.repeat 10#usize aspis_core.field.QM31.ZERO, s2, 0#u32) x →
            NoFireAt34_r35 dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) built.columns x) ∧
        ∃ (pF : Array aspis_core.field.QM31 10#usize) (rF : aspis_core.field.QM31)
          (tF : r1_wire.SemanticTranscript H) (oF : alloc.vec.Vec U8),
          host_sumcheck.prove_sumcheck_folded dg
            (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error dg
              (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg))
            tr out s2 built.columns (pub, built.challenges, built.challenges.eta, dc) = ok (.Ok (pF, rF), tF, oF) ∧
          (∀ q ∈ pF.val, CanonQM31 q) ∧ CanonQM31 rF ∧
          ∃ base : Nat → QM31Exact,
            (∀ i, i < 10 → (selectorLine base 9 i).eval (absQM31 pF[9]!) = absQM31 pF[i]!) ∧
            absQM31 rF = (roundOracleTerm(sp, built.columns, built.challenges, built.challenges.eta, dc, base, 9#u32)).eval
              (absQM31 pF[9]!)) := by
  obtain ⟨dc, total, q0, q1, q2, q3, s1, s2, tr, out,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, hforall, hprove⟩ :=
    entry_sumcheck_corollary38 platform takeRow contents sortRow dedupRow trailing asSlice
      std mapRow optU32 andT andW anyR pairEq mapRowG cloneRow
      dg chk st pub compiled variant hash hspend sp hsp noised_c1 noised material applied
      d g h1p built commitments be' hcl hap hpad hbm
  obtain ⟨_, tables0, hnew⟩ :=
    folded_new_ok_of_built platform asSlice dg
      (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)
      pub compiled noised applied.mask_only_c1 d g h1p commitments hash variant built be' hbm
  exact ⟨dc, total, q0, q1, q2, q3, s1, s2, tr, out,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨tables0, hnew, hforall tables0 hnew⟩, hprove⟩

/-- Companion to `I3.checks_never_fire38`: the `Folded.new built.columns = ok tables0`
guard in (C4) is discharged existentially under the exact same hypotheses. -/
theorem checks_never_fire38_exists (platform : I1.PlatformWord64) (t1 : StdMemTakeVecM31ReturnsOld)
    (t2 : StdMemTakeArrVecM31ReturnsOld) (t3 : StdMemTakeVecQM31ReturnsOld) (tf : StdArrayTryFromVecAdopted16Nov)
    (contents : StdVecReserveContents) (sortRow : StdSortUnstableU16Adopted16Nov) (dedupRow : StdVecDedupU16Adopted16Nov)
    (trailing : StdU16TrailingZerosAdopted16Nov) (asSlice : StdVecAsSliceQM31Adopted16Nov)
    (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31) (optU32 : I1.StdOptionEqU32) (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22) (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver) (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (mapRowG : MapRows35S7) (cloneRow : StdRangeCloneUsize19) (optEq : StdOptionEqQM31)
    {H C T2 T1 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2) (store : StateOnlyMaskNonceStore T1)
    (payment : Payment32) (compiled : I1.Compilation) (hcomp : CompileReturn32 payment compiled)
    (pub : r0.Public) (hpub : pub = publicOf32 payment compiled) (variant : transport.Variant)
    (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) (hash : H)
    (binding : Array U8 32#usize) (ctx : aspis_core.state_only_hiding.StateOnlyHidingContext) (ns0 ns1 : T1)
    (reserved : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets) (material : StateOnlyMaskMaterial)
    (noised_c1 noised_c11 : aspis_statement.state_only_trace.StateOnlyTraceFoundation) (val1 : AppliedStateOnlyMasks)
    (val2 : Array U16 64#usize) (val3 : alloc.vec.Vec aspis_core.field.QM31) (val4 g h1p : Array aspis_core.field.QM31 1024#usize)
    (hres : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
      dg store attempt hash binding ctx ns0 = ok (core.result.Result.Ok (reserved, material), ns1))
    (hcl : aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone compiled.semantic_c1 = ok noised_c1)
    (happ : apply_pool_v1_pair_forest_mask_material_v1 noised_c1 material = ok (core.result.Result.Ok val1, noised_c11))
    (hmask : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1
      = ok (core.result.Result.Ok val2))
    (hd : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_pair_forest_zero_factor_d_with_digest dg reserved hash ctx
      = ok (core.result.Result.Ok val3))
    (htf : Array.Insts.CoreConvertTryFromVecVec.try_from alloc.alloc.Global 1024#usize val3 = ok (core.result.Result.Ok val4))
    (hg : core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg chk st) val1.g = ok g)
    (hh : core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg chk st) val1.h1_padding = ok h1p) :
    -- (C1) padding site
    (alloc.vec.Vec.len val1.g = 1024#usize ∧ alloc.vec.Vec.len val1.h1_padding = 1024#usize ∧
      prover.count_inactive_balanced (Array.to_slice noised_c11.c1) val2 = ok 16#usize ∧
      prover.count_inactive_balanced (Array.to_slice val1.mask_only_c1) val2 = ok 10#usize ∧
      prover.inactive_sum_k (Array.to_slice val4) val2 = ok aspis_core.field.QM31.ZERO ∧
      prover.inactive_sum_k (Array.to_slice g) val2 = ok aspis_core.field.QM31.ZERO ∧
      prover.inactive_sum_k (Array.to_slice h1p) val2 = ok aspis_core.field.QM31.ZERO) ∧
    -- (C2) helper public site
    (∀ c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize,
      core.array.from_fn 26#usize
        (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg
          (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (noised_c11, val1.mask_only_c1) = ok c1 →
      host_semantic.noncanonical_inputs c1 val4 g = ok false) ∧
    -- (C3) padding application, helper length, helper sum (in `build_with_helper_mode`)
    (∀ (lam chi : aspis_core.field.QM31), CanonQM31 lam → CanonQM31 chi →
      ∀ (hv : alloc.vec.Vec aspis_core.field.QM31),
      (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg
        (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)).call_once
        (compiled, pub) (lam, chi) = ok (core.result.Result.Ok hv) →
      ∀ (s4 : Slice aspis_core.field.QM31) (back : Slice aspis_core.field.QM31 → alloc.vec.Vec aspis_core.field.QM31),
      lift (alloc.vec.Vec.deref_mut hv) = ok (s4, back) →
      ∀ (s6 : Slice aspis_core.field.QM31) (r7 : core.result.Result Unit StateOnlyMaskBuildError),
      apply_pool_v1_pair_forest_h1_padding_mask_v1 s4 (Array.to_slice h1p) = ok (r7, s6) →
      ∀ (s7 : Slice aspis_core.field.QM31), alloc.vec.Vec.as_slice alloc.alloc.Global (back s6) = ok s7 →
      ∀ (r9 : core.result.Result (Array aspis_core.field.QM31 1024#usize) core.array.TryFromSliceError),
      core.array.TryFromSharedArraySlice.try_from 1024#usize s7 = ok r9 →
      r7 = core.result.Result.Ok () ∧
      ∃ a : Array aspis_core.field.QM31 1024#usize, r9 = core.result.Result.Ok a ∧
        ∀ (o : Option aspis_core.field.QM31) (b : Bool),
          aspis_statement.state_only_semantic.state_only_copy_helper_sum (Array.to_slice a) = ok o →
          core.cmp.PartialEq.ne.trait_default
            (core.option.Option.Insts.CoreCmpPartialEqOption aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31) o
            (some aspis_core.field.QM31.ZERO) = ok b → b = false) ∧
    -- (C4) from the `Ok` return of `build_with_material`
    (∀ (sp : SemanticPublic), r0.Public.semantic pub = ok sp →
      ∀ (built : host_semantic.BuiltSemantics H) (commitments be' : prover.Backend H),
      host_semantic.build_with_material dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) pub compiled
        noised_c11 val1.mask_only_c1 val4 g h1p commitments hash variant = ok (core.result.Result.Ok built, be') →
      (∀ (v1 : alloc.vec.Vec aspis_core.field.QM31), Array.index_usize built.columns 26#usize = ok v1 →
        ∀ (o : Option aspis_core.field.QM31) (b : Bool),
          aspis_statement.state_only_semantic.state_only_copy_helper_sum (alloc.vec.Vec.deref v1) = ok o →
          prover.is_some_zero o = ok b → b = true) ∧
      ∃ (dc : Array aspis_core.field.QM31 1024#usize) (total q0 q1 q2 q3 s1 s2 : aspis_core.field.QM31)
      (tr : r1_wire.SemanticTranscript H) (out : alloc.vec.Vec U8),
      host_semantic.rows_mask_sum built.columns = ok total ∧
      transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy variant val4 = ok dc ∧
      host_semantic.side_fold dc 0#usize = ok q0 ∧ aspis_core.field.QM31.mul_m31 q0 512#u32 = ok q1 ∧
      aspis_core.field.QM31.add total q1 = ok s1 ∧ host_semantic.side_fold dc 1#usize = ok q2 ∧
      aspis_core.field.QM31.mul_m31 q2 512#u32 = ok q3 ∧ aspis_core.field.QM31.add s1 q3 = ok s2 ∧
      (∀ base : Nat → QM31Exact,
        (∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp built.columns built.challenges (selectorLine
          (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val)
          (0#u32).val)).eval 0) +
        ∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp built.columns built.challenges (selectorLine
          (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val)
          (0#u32).val)).eval 1 = 0) ∧
      ((∃ tables0, host_sumcheck.Folded.new built.columns = ok tables0 ∧
          ∀ x, Relation.ReflTransGen
            (Pin3Redo.FoldStep dg (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) built.columns)
            (tr, out, (pub, built.challenges, built.challenges.eta, dc), tables0,
              Array.repeat 10#usize aspis_core.field.QM31.ZERO, s2, 0#u32) x →
            NoFireAt34_r35 dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) built.columns x) ∧
        ∃ (pF : Array aspis_core.field.QM31 10#usize) (rF : aspis_core.field.QM31)
          (tF : r1_wire.SemanticTranscript H) (oF : alloc.vec.Vec U8),
          host_sumcheck.prove_sumcheck_folded dg
            (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error dg
              (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)) (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg))
            tr out s2 built.columns (pub, built.challenges, built.challenges.eta, dc) = ok (.Ok (pF, rF), tF, oF) ∧
          (∀ q ∈ pF.val, CanonQM31 q) ∧ CanonQM31 rF ∧
          ∃ base : Nat → QM31Exact,
            (∀ i, i < 10 → (selectorLine base 9 i).eval (absQM31 pF[9]!) = absQM31 pF[i]!) ∧
            absQM31 rF = (roundOracleTerm(sp, built.columns, built.challenges, built.challenges.eta, dc, base, 9#u32)).eval
              (absQM31 pF[9]!))) := by
  obtain ⟨hC1, hC2, hC3, hC4⟩ :=
    checks_never_fire38 platform t1 t2 t3 tf contents sortRow dedupRow trailing asSlice
      std mapRow optU32 andT andW anyR pairEq mapRowG cloneRow optEq
      dg chk st store payment compiled hcomp pub hpub variant attempt hash binding ctx ns0 ns1
      reserved material noised_c1 noised_c11 val1 val2 val3 val4 g h1p hres hcl happ hmask hd htf hg hh
  refine ⟨hC1, hC2, hC3, ?_⟩
  intro sp hsp built commitments be' hbm
  obtain ⟨hhelp, dc, total, q0, q1, q2, q3, s1, s2, tr, out,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, hforall, hprove⟩ := hC4 sp hsp built commitments be' hbm
  obtain ⟨_, tables0, hnew⟩ :=
    folded_new_ok_of_built platform asSlice dg
      (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg)
      pub compiled noised_c11 val1.mask_only_c1 val4 g h1p commitments hash variant built be' hbm
  exact ⟨hhelp, dc, total, q0, q1, q2, q3, s1, s2, tr, out,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨tables0, hnew, hforall tables0 hnew⟩, hprove⟩

#print axioms folded_new_ok_of_built
#print axioms entry_sumcheck_corollary38_exists
#print axioms checks_never_fire38_exists

end I3
