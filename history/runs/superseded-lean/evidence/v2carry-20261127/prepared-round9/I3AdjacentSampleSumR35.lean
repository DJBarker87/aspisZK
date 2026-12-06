import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import I3AdjacentCallback
import I3FixedSampleSum
import I3AdjacentCallbackR35
import I3FixedSampleCallbackR35
import I3FeeBundlesS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- The later round's native sample enumeration at a Boolean sample equals one half of the
earlier round's complete sum at the earlier challenge. -/
theorem adjacent_sample_sum_polynomial_r35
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
    (base base' : Nat → QM31Exact) (ch x : QM31Exact) (r R : U32)
    (hr : r.val < 9) (hR : R.val = r.val+1)
    (hb' : ∀ j, j < R.val → base' j = if j = r.val then ch else base j)
    (upper : Bool) (hx : x = if upper then 1 else 0)
    (eprefix : ∀ i, i ≤ R.val → (selectorLine base' R.val i).eval x=absQM31 point[i]!)
    (pointOut : Array aspis_core.field.QM31 10#usize)
    (success : host_sumcheck.sample_sum (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) point R
      (columns,self,c,eta,coefficients)=ok (.Ok out,pointOut,captureOut)) :
    CanonQM31 out ∧ absQM31 out=(sampleSumPolynomial
      (fun a => sampleOracleTerm(sp,columns,c,eta,coefficients,base,r,U32.wrapping_sub 9#u32 r,
        (if upper then 2^(8-r.val)+a else a)))
      (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 R)).val).eval ch := by
  have hRlt : R.val < 10 := by omega
  have hremR := round_remaining_shape R hRlt
  have hcount := round_assignment_count platform R hRlt
  have hsize := round_assignment_bound platform R hRlt
  have hcnt : (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 R)).val = 2^(8-r.val) := by
    rw [hcount]; congr 1; omega
  let Good := fun (pt : Array aspis_core.field.QM31 10#usize)
    (oracle : host_semantic.build_with_helper_mode.closure_3 H T1 T2) =>
      oracle=(columns,self,c,eta,coefficients) ∧ (∀ q ∈ pt.val, CanonQM31 q) ∧
        ∀ i, i ≤ R.val → (selectorLine base' R.val i).eval x=absQM31 pt[i]!
  have initial : Good point (columns,self,c,eta,coefficients) := ⟨rfl,cpoint,eprefix⟩
  have callback : ∀ current currentOracle assignment next nextOracle q,
      Good current currentOracle → assignment < Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 R) →
      host_sumcheck.set_suffix current R (U32.wrapping_sub 9#u32 R) assignment=ok next →
      (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit).call_mut currentOracle next=ok (.Ok q,nextOracle) →
      Good next nextOracle ∧ CanonQM31 q ∧ absQM31 q=
        ((fun a => sampleOracleTerm(sp,columns,c,eta,coefficients,base,r,U32.wrapping_sub 9#u32 r,
          (if upper then 2^(8-r.val)+a else a))) assignment.val).eval ch := by
    intro current currentOracle assignment next nextOracle q hgood hlt hs hc
    rcases hgood with ⟨eoracle,cCurrent,eCurrent⟩
    subst currentOracle
    have hltv : assignment.val < 2^(8-r.val) := by
      have h : assignment.val < (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 R)).val := hlt
      omega
    have hassign : assignment.val < 1024 := by omega
    obtain ⟨cq,eq,eo,cn,en⟩ := fixed_sample_callback_r35 digest fn commit columns self c eta coefficients current q nextOracle
      platform mapRow cloneRow sp cpub hsp hcols cCurrent clambda cchi ctheta cmu czc ceta cd ca cw
      base' x R (U32.wrapping_sub 9#u32 R) hremR assignment hassign eCurrent next hs hc
    have ea := adjacent_sample_callback_r35 digest fn commit columns self c eta coefficients current q nextOracle
      platform mapRow cloneRow sp cpub hsp hcols cCurrent clambda cchi ctheta cmu czc ceta cd ca cw
      base base' ch x r R hr hR hb' upper hx assignment hltv eCurrent next hs hc
    exact ⟨⟨eo,cn,en⟩,cq,ea⟩
  obtain ⟨hgood,co,eo⟩ := sample_sum_polynomial platform (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit)
    R point pointOut (columns,self,c,eta,coefficients) captureOut out Good initial
    (fun a => sampleOracleTerm(sp,columns,c,eta,coefficients,base,r,U32.wrapping_sub 9#u32 r,
      (if upper then 2^(8-r.val)+a else a))) ch hsize callback success
  exact ⟨co,eo⟩

#print axioms adjacent_sample_sum_polynomial_r35
end I3
