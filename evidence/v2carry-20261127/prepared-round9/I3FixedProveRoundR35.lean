import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import I3FixedRoundBoundary
import I3ProveRoundTailReadback
import I3FixedRoundBoundaryR35
import I3FixedRoundInterpolationR35
import I3FixedRoundValuesR35
import I3FeeBundlesS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
theorem fixed_prove_round_polynomial_r35
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (columns : QColumns) (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) (point : Array aspis_core.field.QM31 10#usize)
    (captureOut : host_semantic.build_with_helper_mode.closure_3 H T1 T2)
    (platform : I1.PlatformWord64) (mapRow : MapRows35S7) (cloneRow : StdRangeCloneUsize19)
    (sp : DigestPublic) (cpub : DigestPublicCanonicalS7 sp)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self=ok sp)
    (hcols : ColumnShape columns) (cpoint : ∀ q ∈ point.val, CanonQM31 q)
    (clambda : CanonQM31 c.lambda) (cchi : CanonQM31 c.chi) (ctheta : CanonQM31 c.theta)
    (cmu : CanonQM31 c.mu) (czc : ∀ q ∈ c.zc.val, CanonQM31 q)
    (ceta : CanonQM31 eta) (cd : ∀ q ∈ coefficients.val, CanonQM31 q)
    (ca : CanonM31 sp.asset_id) (cw : CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (base : Nat → QM31Exact) (round : U32) (hr : round.val < 10)
    (eprefix : ∀ i, i < round.val → absQM31 point[i]! =base i)
    (pointOut : Array aspis_core.field.QM31 10#usize) (values : Array aspis_core.field.QM31 28#usize)
    (coefficientsOut : Array aspis_core.field.QM31 28#usize)
    (hi : host_sumcheck.interpolate values=ok coefficientsOut)
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (running boundary : aspis_core.field.QM31) (cr : CanonQM31 running)
    (er : absQM31 running=(roundOracleTerm(sp,columns,c,eta,coefficients,base,round)).eval 0+
      (roundOracleTerm(sp,columns,c,eta,coefficients,base,round)).eval 1)
    (hb : aspis_core.state_only_sumcheck.state_only_boundary_sum coefficientsOut=ok boundary)
    (transcriptOut : r1_wire.SemanticTranscript H) (outputOut : alloc.vec.Vec U8)
    (finalPoint : Array aspis_core.field.QM31 10#usize)
    (finalCapture : host_semantic.build_with_helper_mode.closure_3 H T1 T2) (runningOut : aspis_core.field.QM31)
    (proofRun : host_sumcheck.prove_round digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) transcript output point running round
      (columns,self,c,eta,coefficients)=ok (.Ok runningOut,transcriptOut,outputOut,finalPoint,finalCapture))
    (success : host_sumcheck.round_values (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) point round
      (columns,self,c,eta,coefficients)=ok (.Ok values,pointOut,captureOut)) :
    ∃ wire challenge,
      r1_wire.SemanticTranscript.semantic digest transcript (U8.wrapping_add 15#u8 (UScalar.cast .U8 round))
        (alloc.vec.Vec.deref wire)=ok (.Ok challenge,transcriptOut) ∧
      finalCapture=(columns,self,c,eta,coefficients) ∧
      (CanonQM31 challenge → (∀ q ∈ finalPoint.val, CanonQM31 q) ∧ CanonQM31 runningOut ∧
        absQM31 runningOut=(roundOracleTerm(sp,columns,c,eta,coefficients,base,round)).eval (absQM31 challenge) ∧
        ∀ i, i ≤ round.val → (selectorLine base round.val i).eval (absQM31 challenge)=absQM31 finalPoint[i]!) := by
  obtain ⟨polyEq,boundaryEq,tailEq⟩ := fixed_round_boundary_r35 digest fn commit columns self c eta coefficients point captureOut
    platform mapRow cloneRow sp cpub hsp hcols cpoint clambda cchi ctheta cmu czc ceta cd ca cw
    base round hr eprefix pointOut values coefficientsOut hi transcript output running boundary cr er hb success
  obtain ⟨co,eq⟩ := fixed_round_interpolation_r35 digest fn commit columns self c eta coefficients point captureOut
    platform mapRow cloneRow sp cpub hsp hcols cpoint clambda cchi ctheta cmu czc ceta cd ca cw
    base round hr eprefix pointOut values coefficientsOut hi success
  obtain ⟨ec,cp,ep,cv,ev⟩ := fixed_round_values_polynomial_r35 digest fn commit columns self c eta coefficients point captureOut
    platform mapRow cloneRow sp cpub hsp hcols cpoint clambda cchi ctheta cmu czc ceta cd ca cw
    base round hr eprefix pointOut values success
  rw [tailEq] at proofRun
  obtain ⟨wire,challenge,hs,ecap,hresult⟩ := prove_round_tail_polynomial platform digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit)
    transcript transcriptOut output outputOut pointOut finalPoint round hr captureOut finalCapture coefficientsOut runningOut
    cp co base ep _ polyEq proofRun
  exact ⟨wire,challenge,hs,ecap.trans ec,hresult⟩

#print axioms fixed_prove_round_polynomial_r35
end I3
