import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import I3AdjacentSampleSum
import I3RoundValuesLaw
import I3FixedRoundValues
import I3FixedRoundDegree
import I3BinarySuffixSum
import I3AdjacentSampleSumR35
import I3FixedRoundValuesR35
import I3FixedSampleSumR35
import I3FeeBundlesS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- The later round's two Boolean endpoint sums are the earlier round's polynomial at the
earlier challenge.  Both are read from the same native sample enumeration; the later round's
success provides the oracle values, no environment-universal law is used. -/
theorem fixed_round_adjacent_r35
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
    (base base' : Nat → QM31Exact) (ch : QM31Exact) (r R : U32)
    (hr : r.val < 9) (hR : R.val = r.val+1)
    (hb' : ∀ j, j < R.val → base' j = if j = r.val then ch else base j)
    (eprefix : ∀ i, i < R.val → absQM31 point[i]! =base' i)
    (pointOut : Array aspis_core.field.QM31 10#usize) (values : Array aspis_core.field.QM31 28#usize)
    (success : host_sumcheck.round_values (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) point R
      (columns,self,c,eta,coefficients)=ok (.Ok values,pointOut,captureOut)) :
    (roundOracleTerm(sp,columns,c,eta,coefficients,base',R)).eval 0+
      (roundOracleTerm(sp,columns,c,eta,coefficients,base',R)).eval 1=
        (roundOracleTerm(sp,columns,c,eta,coefficients,base,r)).eval ch := by
  have hR10 : R.val < 10 := by omega
  obtain ⟨ec,cp,ep,cv,ev⟩ := fixed_round_values_polynomial_r35 digest fn commit columns self c eta coefficients point captureOut
    platform mapRow cloneRow sp cpub hsp hcols cpoint clambda cchi ctheta cmu czc ceta cd ca cw
    base' R hR10 eprefix pointOut values success
  have hcnt : (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 R)).val = 2^(8-r.val) := by
    rw [round_assignment_count platform R hR10]; congr 1; omega
  have hcr : (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 r)).val = 2^((8-r.val)+1) := by
    rw [round_assignment_count platform r (by omega)]; congr 1; omega
  let S : Bool → QM31Exact := fun b => (sampleSumPolynomial
    (fun a => sampleOracleTerm(sp,columns,c,eta,coefficients,base,r,U32.wrapping_sub 9#u32 r,
      (if b then 2^(8-r.val)+a else a)))
    (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 R)).val).eval ch
  have sl : ∀ (sample : Usize) (current : Array aspis_core.field.QM31 10#usize)
      (oracle : host_semantic.build_with_helper_mode.closure_3 H T1 T2)
      (value : aspis_core.field.QM31) (next : Array aspis_core.field.QM31 10#usize)
      (oracle1 : host_semantic.build_with_helper_mode.closure_3 H T1 T2), sample.val < 28 →
      (oracle=(columns,self,c,eta,coefficients)) → (∀ q ∈ current.val, CanonQM31 q) →
      (∀ i, i ≤ R.val → (selectorLine base' R.val i).eval (sample.val : QM31Exact)=absQM31 current[i]!) →
      host_sumcheck.sample_sum (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) current R oracle=ok (.Ok value,next,oracle1) →
      oracle1=(columns,self,c,eta,coefficients) ∧ (∀ q ∈ next.val, CanonQM31 q) ∧
        (∀ i, i < R.val → absQM31 next[i]! =base' i) ∧ CanonQM31 value ∧
        ((sample.val=0 → absQM31 value=S false) ∧ (sample.val=1 → absQM31 value=S true)) := by
    intro sample current oracle value next oracle1 hs ho hc he hsample
    subst oracle
    obtain ⟨eo,cn,en,cv,ev'⟩ := fixed_sample_sum_polynomial_r35 digest fn commit columns self c eta coefficients current value oracle1
      platform mapRow cloneRow sp cpub hsp hcols hc clambda cchi ctheta cmu czc ceta cd ca cw
      base' (sample.val : QM31Exact) R (round_remaining_shape R hR10) he (round_assignment_bound platform R hR10) next hsample
    refine ⟨eo,cn,?_,cv,?_,?_⟩
    · intro i hi
      have heq := en i (Nat.le_of_lt hi)
      simp only [selectorLine,if_neg (show i≠R.val by omega),Polynomial.eval_C] at heq
      exact heq.symm
    · intro h0
      have hx : (sample.val : QM31Exact) = if false then 1 else 0 := by rw [h0]; simp
      exact (adjacent_sample_sum_polynomial_r35 digest fn commit columns self c eta coefficients current value oracle1
        platform mapRow cloneRow sp cpub hsp hcols hc clambda cchi ctheta cmu czc ceta cd ca cw
        base base' ch (sample.val : QM31Exact) r R hr hR hb' false hx he next hsample).2
    · intro h1
      have hx : (sample.val : QM31Exact) = if true then 1 else 0 := by rw [h1]; simp
      exact (adjacent_sample_sum_polynomial_r35 digest fn commit columns self c eta coefficients current value oracle1
        platform mapRow cloneRow sp cpub hsp hcols hc clambda cchi ctheta cmu czc ceta cd ca cw
        base base' ch (sample.val : QM31Exact) r R hr hR hb' true hx he next hsample).2
  have law := round_values_from_samples_law platform
    (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit)
    R hR10 base' (fun j v => (j=0 → absQM31 v=S false) ∧ (j=1 → absQM31 v=S true))
    (fun oracle => oracle=(columns,self,c,eta,coefficients)) sl point pointOut
    (columns,self,c,eta,coefficients) captureOut values rfl cpoint eprefix success
  have h0 := (ev ⟨0,by decide⟩).symm.trans ((law.2.2.2.2 ⟨0,by decide⟩).1 rfl)
  have h1 := (ev ⟨1,by decide⟩).symm.trans ((law.2.2.2.2 ⟨1,by decide⟩).2 rfl)
  change (roundOracleTerm(sp,columns,c,eta,coefficients,base',R)).eval ((0:Nat):QM31Exact)=S false at h0
  change (roundOracleTerm(sp,columns,c,eta,coefficients,base',R)).eval ((1:Nat):QM31Exact)=S true at h1
  rw [Nat.cast_zero] at h0
  rw [Nat.cast_one] at h1
  rw [h0,h1,hcr,binary_suffix_eval_split]
  simp only [S,hcnt,Bool.false_eq_true,ite_false,ite_true]

#print axioms fixed_round_adjacent_r35
end I3
