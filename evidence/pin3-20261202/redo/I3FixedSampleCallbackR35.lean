import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import I3CompleteOracleReadback
import I3SampleOracleTerm
import I3SuffixQueryReadback
import I3CompleteOracleReadbackR35
import I3FeeBundlesS7
set_option maxRecDepth 16384
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
theorem fixed_sample_callback_r35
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
    (base : Nat → QM31Exact) (x : QM31Exact) (round remaining : U32)
    (hr : round.val+remaining.val=9) (assignment : Usize) (hassign : assignment.val < 1024)
    (eprefix : ∀ i, i ≤ round.val → (selectorLine base round.val i).eval x=absQM31 point[i]!)
    (next : Array aspis_core.field.QM31 10#usize)
    (hsuffix : host_sumcheck.set_suffix point round remaining assignment=ok next)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (hclaims : host_semantic.point_claims columns next=ok (.Ok claims))
    (success : host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error.call_mut digest fn commit
      (self,c,eta,coefficients) (claims,next)=ok (.Ok out,captureOut)) :
    CanonQM31 out ∧ absQM31 out=(sampleOracleTerm(sp,columns,c,eta,coefficients,base,round,remaining,assignment.val)).eval x ∧
      captureOut=(self,c,eta,coefficients) ∧ (∀ q ∈ next.val, CanonQM31 q) ∧
      ∀ i, i ≤ round.val → (selectorLine base round.val i).eval x=absQM31 next[i]! := by
  obtain ⟨cn,en,eq⟩ := set_suffix_query platform round remaining assignment hr base x point next cpoint eprefix hsuffix
  have eassignment : assignment=I2.usizen9 assignment.val := by
    apply UScalar.eq_of_val_eq
    rw [I2.usizen9_val _ (by omega)]
  have eq' : ∀ i, i < 10 →
      (selectorLine (suffixBase base round remaining (I2.usizen9 assignment.val) remaining.val) round.val i).eval x=absQM31 next[i]! := by
    rw [←eassignment]
    exact eq
  obtain ⟨ec,co,eo⟩ := host_oracle_polynomial_r35 digest fn commit columns self c eta coefficients claims next out captureOut
    platform mapRow cloneRow sp cpub hsp hcols cn clambda cchi ctheta cmu czc ceta cd ca cw
    (selectorLine (suffixBase base round remaining (I2.usizen9 assignment.val) remaining.val) round.val) x eq' hclaims success
  exact ⟨co,eo,ec,cn,en⟩

#print axioms fixed_sample_callback_r35
end I3
