import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import I3DefaultReadCoherence
import I3HostOracleCalls
import I3HostMaskArray1
import I3HostMaskArray2
import I3PublicTerminalReadback
import I3CompleteOracleModel
import I3PublicTerminalReadbackR35
import I3FeeBundlesS7
set_option maxRecDepth 16384
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem host_oracle_polynomial_r35
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (columns : QColumns) (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (point : Array aspis_core.field.QM31 10#usize)
    (out : aspis_core.field.QM31) (captureOut : host_semantic.build_with_helper_mode.closure_3 H T1 T2)
    (platform : I1.PlatformWord64) (mapRow : MapRows35S7) (cloneRow : StdRangeCloneUsize19)
    (sp : DigestPublic) (cpub : DigestPublicCanonicalS7 sp)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self=ok sp)
    (hcols : ColumnShape columns) (cpoint : ∀ q ∈ point.val, CanonQM31 q)
    (clambda : CanonQM31 c.lambda) (cchi : CanonQM31 c.chi) (ctheta : CanonQM31 c.theta)
    (cmu : CanonQM31 c.mu) (czc : ∀ q ∈ c.zc.val, CanonQM31 q)
    (ceta : CanonQM31 eta) (cd : ∀ q ∈ coefficients.val, CanonQM31 q)
    (ca : CanonM31 sp.asset_id) (cw : CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (coord : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ecoord : ∀ j, j < 10 → (coord j).eval x=absQM31 point[j]!)
    (hclaims : host_semantic.point_claims columns point=ok (.Ok claims))
    (success : host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error.call_mut digest fn commit
      (self,c,eta,coefficients) (claims,point)=ok (.Ok out,captureOut)) :
    captureOut=(self,c,eta,coefficients) ∧ CanonQM31 out ∧
      absQM31 out=(actualMaskPolynomial columns coord+C (absQM31 eta)*actualTerminalPolynomial sp columns c coord+
        actualExtraPolynomial coefficients coord).eval x := by
  obtain ⟨terminal,c1,masks,row,g,mask,product,subtotal,a,b,extra,
    hterminal,hc1,hmasks,hrow,hg,hmask,hproduct,hsubtotal,ha,hb,hextra,hout,ecapture⟩ :=
      host_oracle_calls digest fn commit self c eta coefficients claims point out captureOut success
  let lanes := claimAtPolynomial columns (fun i : Fin 10 => coord i.val)
  obtain ⟨cc,eclaims⟩ := point_claims_natural_polynomial platform columns point claims hcols cpoint
    (fun i => coord i.val) x (by intro i; simpa only [qm31_get_coherent,qm31_array_get_coherent] using ecoord i.val i.isLt) hclaims
  have cc0 : ∀ q ∈ (claims[0]!).val, CanonQM31 q := by simpa only [qm31_get_coherent,qm31_array_get_coherent,show (0 : Fin 3).val=0 from rfl] using cc ⟨0,by decide⟩
  have eclaims0 : ∀ j, j < 29 → (lanes 0 j).eval x=absQM31 (claims[0]!)[j]! :=
    by intro j hj; simpa only [qm31_get_coherent,qm31_array_get_coherent] using eclaims 0 j (by decide) hj
  obtain ⟨ct,et⟩ := public_terminal_polynomial_r35 platform mapRow cloneRow self sp cpub hsp claims point c (by simpa only [qm31_get_coherent,qm31_array_get_coherent,show (0 : Fin 3).val=0 from rfl] using cc) cpoint
    clambda cchi ctheta cmu czc ca cw lanes coord x (by simpa only [qm31_get_coherent,qm31_array_get_coherent] using eclaims) ecoord terminal hterminal
  obtain ⟨cfirst,efirst⟩ := host_mask_array_1_polynomial platform digest fn commit claims cc0 (lanes 0) x eclaims0 c1 hc1
  obtain ⟨cmasks,emasks⟩ := host_mask_array_2_polynomial platform digest fn commit claims cc0 (lanes 0) x eclaims0 masks hmasks
  have erow := I2.index_read claims 0#usize row hrow
  have crow : ∀ q ∈ row.val, CanonQM31 q := by simpa only [erow,show (0#usize).val=0 from rfl] using cc0
  have cg := I1.array_index_preserves CanonQM31 row crow 27#usize g hg
  have eg : (lanes 0 27).eval x=absQM31 g := by
    rw [I2.index_read row 27#usize g hg,erow]
    exact eclaims0 27 (by decide)
  obtain ⟨cmask,emask⟩ := selected_mask_polynomial platform c1 masks g point cfirst cmasks cg cpoint
    (lanes 0) (fun i => lanes 0 (16+i)) coord (lanes 0 27) x
    (by simpa only [zero_add,qm31_get_coherent,qm31_array_get_coherent] using efirst)
    (by simpa only [qm31_get_coherent,qm31_array_get_coherent] using emasks)
    (by simpa only [qm31_get_coherent,qm31_array_get_coherent] using ecoord) eg mask hmask
  have emask' : absQM31 mask=(actualMaskPolynomial columns coord).eval x := by
    simpa only [actualMaskPolynomial,lanes] using emask
  have et' : absQM31 terminal=(actualTerminalPolynomial sp columns c coord).eval x := by
    simpa only [actualTerminalPolynomial,actualSelectedPolynomial,lanes] using et
  obtain ⟨cproduct,eproduct⟩ := qm31_mul_polynomial eta terminal product ceta ct (C (absQM31 eta)) (actualTerminalPolynomial sp columns c coord) x
    (by simp only [Polynomial.eval_C]) et' hproduct
  obtain ⟨csubtotal,esubtotal⟩ := qm31_add_polynomial mask product subtotal cmask cproduct (actualMaskPolynomial columns coord) _ x emask' eproduct hsubtotal
  have cpa := I1.array_index_preserves CanonQM31 point cpoint 8#usize a ha
  have cpb := I1.array_index_preserves CanonQM31 point cpoint 9#usize b hb
  have epa : (coord 8).eval x=absQM31 a := by rw [I2.index_read point 8#usize a ha]; exact ecoord 8 (by decide)
  have epb : (coord 9).eval x=absQM31 b := by rw [I2.index_read point 9#usize b hb]; exact ecoord 9 (by decide)
  obtain ⟨ce,ee⟩ := returned_total (extra_polynomial platform coefficients cd a b cpa cpb (coord 8) (coord 9) x epa epb) hextra
  have ee' : absQM31 extra=(actualExtraPolynomial coefficients coord).eval x := ee
  obtain ⟨co,eo⟩ := qm31_add_polynomial subtotal extra out csubtotal ce _ (actualExtraPolynomial coefficients coord) x esubtotal ee' hout
  exact ⟨ecapture,co,eo⟩

#print axioms host_oracle_polynomial_r35
end I3
