import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import I3AdjacentQuery
import I3FixedSampleCallback
import I3CompleteOracleReadbackR35
import I3FeeBundlesS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- One native oracle call made by the later round's sample enumeration is, read with the
earlier round's coordinate polynomials at the earlier challenge, the earlier round's term for
the corresponding (upper-bit, lower-suffix) assignment. -/
theorem adjacent_sample_callback_r35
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
    (assignment : Usize) (hassign : assignment.val < 2^(8-r.val))
    (eprefix : ∀ i, i ≤ R.val → (selectorLine base' R.val i).eval x=absQM31 point[i]!)
    (next : Array aspis_core.field.QM31 10#usize)
    (hsuffix : host_sumcheck.set_suffix point R (U32.wrapping_sub 9#u32 R) assignment=ok next)
    (success : host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error.call_mut digest fn commit
      (columns,self,c,eta,coefficients) next=ok (.Ok out,captureOut)) :
    absQM31 out=(sampleOracleTerm(sp,columns,c,eta,coefficients,base,r,U32.wrapping_sub 9#u32 r,
      (if upper then 2^(8-r.val)+assignment.val else assignment.val))).eval ch := by
  have hRlt : R.val < 10 := by omega
  have hremR := round_remaining_shape R hRlt
  have hremr := round_remaining_shape r (by omega)
  obtain ⟨cn,en,eq⟩ := set_suffix_query platform R (U32.wrapping_sub 9#u32 R) assignment hremR base' x point next
    cpoint eprefix hsuffix
  have hpow : 2^(8-r.val) ≤ 256 :=
    (Nat.pow_le_pow_right (by decide) (show 8-r.val ≤ 8 by omega)).trans (by norm_num)
  have hfull : (if upper then 2^(8-r.val)+assignment.val else assignment.val) < 65536 := by
    split_ifs <;> omega
  have eassign := I2.usizen9_val (if upper then 2^(8-r.val)+assignment.val else assignment.val) hfull
  have hb'' : ∀ j, j < r.val+1 → base' j = if j = r.val then ch else base j :=
    fun j hj => hb' j (by omega)
  have eq2 : ∀ i, i < 10 →
      (selectorLine (suffixBase base r (U32.wrapping_sub 9#u32 r)
        (I2.usizen9 (if upper then 2^(8-r.val)+assignment.val else assignment.val))
        (U32.wrapping_sub 9#u32 r).val) r.val i).eval ch=absQM31 next[i]! := by
    intro i hi
    have e1 := suffix_line_boolean_query platform base' R (U32.wrapping_sub 9#u32 R) assignment hremR x i
    have e2 := eq i hi
    rw [e1,hR,hx] at e2
    rw [suffix_line_boolean_query platform base r (U32.wrapping_sub 9#u32 r) _ hremr ch i,eassign,
      adjacent_query base base' ch r.val assignment.val hr hassign upper hb'' i hi]
    exact e2
  obtain ⟨ec,co,eo⟩ := host_oracle_polynomial_r35 digest fn commit columns self c eta coefficients next out captureOut
    platform mapRow cloneRow sp cpub hsp hcols cn clambda cchi ctheta cmu czc ceta cd ca cw
    (selectorLine (suffixBase base r (U32.wrapping_sub 9#u32 r)
      (I2.usizen9 (if upper then 2^(8-r.val)+assignment.val else assignment.val))
      (U32.wrapping_sub 9#u32 r).val) r.val) ch eq2 success
  exact eo

#print axioms adjacent_sample_callback_r35
end I3
