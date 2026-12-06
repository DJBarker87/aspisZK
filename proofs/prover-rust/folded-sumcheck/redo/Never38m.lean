import Prover38l
import Prefix38g
import HelperPublic38h
import CompilerRowBindEntry32b
import Padding38a
import I3FeeBundlesS7
import CompilerRowPartialAgree23S7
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


/-- THE CHECK SITES ON EVERY RANDOMNESS (checks_never_fire38, check-site form).  For an input with `CompileReturn32`
(`pub = publicOf32 payment compiled`), for every seed, entropy, nonce store and hash answers, at every emitted check site the
test passes whenever the run reaches it:
 (C1) padding site of `prove_masked_with_attempt`: the `g` / `h1_padding` length tests, the c1 inactive-balanced count 16,
      the mask-only count 10, the `d` / `g` / `h1_padding` inactive-sum tests;
 (C2) helper public site (`noncanonical_inputs` of `build_with_helper_mode`);
 (C3) the padding application (its shape tests, `any_active_row_masked`, the inactive-sum test), the helper length
      conversion, and the helper-sum test of `build_with_helper_mode` (reached: the builder returned `Ok`; `no_pole` false is
      the separate `ActivePole` refusal that fires first);
 (C4) from the `Ok` return of `build_with_material`: the prover-level helper-total test (`h1_total_balanced`), and the
      sumcheck `Boundary 0..9` / `Terminal` sites (no fire at any reachable loop state; `prove_sumcheck` returns `Ok`).
Each conjunct is an implication whose antecedent is the evaluation chain reaching the site (stage equalities of the emitted
code); none assumes the final `Ok` return of the attempt. -/
theorem checks_never_fire38 (platform : I1.PlatformWord64) (t1 : StdMemTakeVecM31ReturnsOld)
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
      ((∀ tables0, host_sumcheck.Folded.new built.columns = ok tables0 →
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
  have hspend : SpendInputPair28 pub compiled := by
    subst hpub; exact spendinput32 payment compiled hcomp
  have hinvc : Inv37 compiled.semantic_c1 := inv37_of_compile38 platform payment compiled hcomp
  obtain ⟨active, hactc, hI, hmo, hdc, hgc, hpc, hz, hps⟩ := prefix_facts_38 platform t1 t2 t3 tf dg chk st store compiled hinvc
    attempt hash binding ctx ns0 ns1 reserved material noised_c1 noised_c11 val1 val2 val3 val4 g h1p hres hcl happ hmask hd htf hg hh
  refine ⟨padding_site_37 platform t1 t2 t3 (tf_contents_of_adopted38 tf) dg chk st store compiled hinvc attempt hash binding ctx ns0 ns1
    reserved material noised_c1 noised_c11 val1 val2 val3 val4 g h1p hres hcl happ hmask hd htf hg hh, ?_, ?_, ?_⟩
  · intro c1 hfrom
    exact helper_public_site38 platform dg _ noised_c11 val1.mask_only_c1 c1 val4 g hfrom hI hmo hdc hgc
  · intro lam chi hlam hchi hv hcall s4 back hps4 s6 r7 hap' s7 hs7 r9 hr9
    exact helper_sites_38 platform std contents mapRow optEq asSlice dg _ pub compiled hspend lam chi hlam hchi hv hcall h1p active
      hactc hpc hz hps s4 back hps4 s6 r7 hap' s7 hs7 r9 hr9
  · intro sp hsp built commitments be' hbm
    have hpad : ∀ r, r < 1024 → CanonQM31 h1p.val[r]! := by
      intro r hr; simpa [Array.to_slice] using hpc r hr
    obtain ⟨hag23, hagC, hcz, hlane, hcp, hlam, hchi, hex, hshape, hdn⟩ :=
      execution_facts38 platform t3 contents sortRow dedupRow trailing asSlice std mapRow optU32 andT andW anyR pairEq dg chk st pub compiled
        variant hash hspend sp hsp noised_c1 noised_c11 material val1 val4 g h1p built commitments be' hcl happ hpad hbm
    refine ⟨?_, ?_⟩
    · intro v1 hv1 o b ho hb
      exact prover_helper_sum_site38 optEq platform built.columns hshape hlane v1 hv1 o ho b hb
    · exact entry_sumcheck_corollary38 platform t3 contents sortRow dedupRow trailing asSlice std mapRow optU32 andT andW anyR pairEq mapRowG cloneRow
        dg chk st pub compiled variant hash hspend sp hsp noised_c1 noised_c11 material val1 val4 g h1p built commitments be'
        hcl happ hpad hbm

#print axioms checks_never_fire38
end I3
