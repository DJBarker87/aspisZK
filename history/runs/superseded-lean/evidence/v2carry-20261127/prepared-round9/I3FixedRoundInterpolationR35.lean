import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import I3FixedRoundValues
import I3RoundPolynomial
import I3FixedRoundValuesR35
import I3FeeBundlesS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
theorem fixed_round_interpolation_r35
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
    (success : host_sumcheck.round_values (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) point round
      (columns,self,c,eta,coefficients)=ok (.Ok values,pointOut,captureOut)) :
    (∀ q ∈ coefficientsOut.val, CanonQM31 q) ∧
      qpoly coefficientsOut=roundOracleTerm(sp,columns,c,eta,coefficients,base,round) := by
  obtain ⟨ec,cp,ep,cv,ev⟩ := fixed_round_values_polynomial_r35 digest fn commit columns self c eta coefficients point captureOut
    platform mapRow cloneRow sp cpub hsp hcols cpoint clambda cchi ctheta cmu czc ceta cd ca cw
    base round hr eprefix pointOut values success
  have co := (interpolate_lagrange platform values coefficientsOut cv hi).1
  have dp := fixed_round_degree sp columns c eta coefficients base round (round_remaining_shape round hr)
  generalize hp : roundOracleTerm(sp,columns,c,eta,coefficients,base,round)=p at *
  refine ⟨co,?_⟩
  apply interpolate_exact platform values coefficientsOut cv hi p (by omega)
  intro j
  simpa only [qm31_get_coherent] using ev j

#print axioms fixed_round_interpolation_r35
end I3
