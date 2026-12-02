import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import I3FixedSampleSum
import I3RoundValuesFromSamples
import I3FixedRoundDegree
import I3RoundShape
import I3FixedSampleSumR35
import I3FeeBundlesS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
theorem fixed_round_values_polynomial_r35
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
    (success : host_sumcheck.round_values (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) point round
      (columns,self,c,eta,coefficients)=ok (.Ok values,pointOut,captureOut)) :
    captureOut=(columns,self,c,eta,coefficients) ∧ (∀ q ∈ pointOut.val, CanonQM31 q) ∧
      (∀ i, i < round.val → absQM31 pointOut[i]! =base i) ∧
      (∀ q ∈ values.val, CanonQM31 q) ∧ ∀ j : Fin 28,
        absQM31 values[j.val]! =(roundOracleTerm(sp,columns,c,eta,coefficients,base,round)).eval (j.val : QM31Exact) := by
  apply round_values_from_samples platform (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit)
    round hr base (roundOracleTerm(sp,columns,c,eta,coefficients,base,round))
    (fun oracle => oracle=(columns,self,c,eta,coefficients)) ?_ point pointOut _ captureOut values rfl cpoint eprefix success
  intro sample current oracle value next oracle1 hs ho hc he hsample
  subst oracle
  obtain ⟨eo,cn,en,cv,ev⟩ := fixed_sample_sum_polynomial_r35 digest fn commit columns self c eta coefficients current value oracle1
    platform mapRow cloneRow sp cpub hsp hcols hc clambda cchi ctheta cmu czc ceta cd ca cw
    base (sample.val : QM31Exact) round (round_remaining_shape round hr) he (round_assignment_bound platform round hr) next hsample
  refine ⟨eo,cn,?_,cv,ev⟩
  intro i hi
  have heq := en i (Nat.le_of_lt hi)
  simp only [selectorLine,if_neg (show i≠round.val by omega),Polynomial.eval_C] at heq
  exact heq.symm

#print axioms fixed_round_values_polynomial_r35
end I3
