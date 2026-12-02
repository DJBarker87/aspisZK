import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import I3FixedSampleCallback
import I3SampleSumReadback
import I3FixedSampleCallbackR35
import I3FeeBundlesS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
theorem fixed_sample_sum_polynomial_r35
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (columns : QColumns) (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) (point : Array aspis_core.field.QM31 10#usize)
    (out : aspis_core.field.QM31) (captureOut : host_semantic.build_with_helper_mode.closure_3 H T1 T2)
    (platform : I1.PlatformWord64) (mapRow : MapRows35S7) (cloneRow : StdRangeCloneUsize19)
    (sp : DigestPublic) (cpub : DigestPublicCanonicalS7 sp)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self=ok sp)
    (hcols : ColumnShape columns) (cpoint : ∀ q ∈ point.val, CanonQM31 q)
    (clambda : CanonQM31 c.lambda) (cchi : CanonQM31 c.chi) (ctheta : CanonQM31 c.theta)
    (cmu : CanonQM31 c.mu) (czc : ∀ q ∈ c.zc.val, CanonQM31 q)
    (ceta : CanonQM31 eta) (cd : ∀ q ∈ coefficients.val, CanonQM31 q)
    (ca : CanonM31 sp.asset_id) (cw : CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (base : Nat → QM31Exact) (x : QM31Exact) (round : U32)
    (hr : round.val+(U32.wrapping_sub 9#u32 round).val=9)
    (eprefix : ∀ i, i ≤ round.val → (selectorLine base round.val i).eval x=absQM31 point[i]!)
    (hsize : (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round)).val ≤ 1024)
    (pointOut : Array aspis_core.field.QM31 10#usize)
    (success : host_sumcheck.sample_sum (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) point round
      (columns,self,c,eta,coefficients)=ok (.Ok out,pointOut,captureOut)) :
    captureOut=(columns,self,c,eta,coefficients) ∧ (∀ q ∈ pointOut.val, CanonQM31 q) ∧
      (∀ i, i ≤ round.val → (selectorLine base round.val i).eval x=absQM31 pointOut[i]!) ∧
      CanonQM31 out ∧ absQM31 out=(sampleSumPolynomial
        (fun a => sampleOracleTerm(sp,columns,c,eta,coefficients,base,round,U32.wrapping_sub 9#u32 round,a))
        (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round)).val).eval x := by
  let Good := fun (pt : Array aspis_core.field.QM31 10#usize)
    (oracle : host_semantic.build_with_helper_mode.closure_3 H T1 T2) =>
      oracle=(columns,self,c,eta,coefficients) ∧ (∀ q ∈ pt.val, CanonQM31 q) ∧
        ∀ i, i ≤ round.val → (selectorLine base round.val i).eval x=absQM31 pt[i]!
  have initial : Good point (columns,self,c,eta,coefficients) := ⟨rfl,cpoint,eprefix⟩
  have callback : ∀ current currentOracle assignment next nextOracle q,
      Good current currentOracle → assignment < Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round) →
      host_sumcheck.set_suffix current round (U32.wrapping_sub 9#u32 round) assignment=ok next →
      (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit).call_mut currentOracle next=ok (.Ok q,nextOracle) →
      Good next nextOracle ∧ CanonQM31 q ∧ absQM31 q=
        (sampleOracleTerm(sp,columns,c,eta,coefficients,base,round,U32.wrapping_sub 9#u32 round,assignment.val)).eval x := by
    intro current currentOracle assignment next nextOracle q hgood hlt hs hc
    rcases hgood with ⟨eoracle,cCurrent,eCurrent⟩
    subst currentOracle
    have hltv : assignment.val < (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round)).val := hlt
    obtain ⟨cq,eq,eo,cn,en⟩ := fixed_sample_callback_r35 digest fn commit columns self c eta coefficients current q nextOracle
      platform mapRow cloneRow sp cpub hsp hcols cCurrent clambda cchi ctheta cmu czc ceta cd ca cw
      base x round (U32.wrapping_sub 9#u32 round) hr assignment (by omega) eCurrent next hs hc
    exact ⟨⟨eo,cn,en⟩,cq,eq⟩
  obtain ⟨hgood,co,eo⟩ := sample_sum_polynomial platform (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit)
    round point pointOut (columns,self,c,eta,coefficients) captureOut out Good initial
    (fun a => sampleOracleTerm(sp,columns,c,eta,coefficients,base,round,U32.wrapping_sub 9#u32 round,a)) x hsize callback success
  exact ⟨hgood.1,hgood.2.1,hgood.2.2,co,eo⟩

#print axioms fixed_sample_sum_polynomial_r35
end I3
