import I3CompleteOracleReadback
import I3LastRoundPolynomial
import I3TerminalCheck
import I3RoundPolynomial
import I3FeeBundlesS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
theorem last_round_terminal_check
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (columns : QColumns) (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) (point : Array aspis_core.field.QM31 10#usize)
    (out : aspis_core.field.QM31) (captureOut : host_semantic.build_with_helper_mode.closure_3 H T1 T2)
    (platform : I1.PlatformWord64) (mapRow : StdArrayMapPointwise19) (cloneRow : StdRangeCloneUsize19)
    (sp : DigestPublic) (cpub : DigestPublicCanonicalS7 sp)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self=ok sp)
    (hcols : ColumnShape columns) (cpoint : ∀ q ∈ point.val, CanonQM31 q)
    (clambda : CanonQM31 c.lambda) (cchi : CanonQM31 c.chi) (ctheta : CanonQM31 c.theta)
    (cmu : CanonQM31 c.mu) (czc : ∀ q ∈ c.zc.val, CanonQM31 q)
    (ceta : CanonQM31 eta) (cd : ∀ q ∈ coefficients.val, CanonQM31 q)
    (ca : CanonM31 sp.asset_id) (cw : CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (base : Nat → QM31Exact)
    (epoint : ∀ i, i < 10 → (selectorLine base 9 i).eval (absQM31 point[9]!)=absQM31 point[i]!)
    (poly : Array aspis_core.field.QM31 28#usize) (cpoly : ∀ q ∈ poly.val, CanonQM31 q)
    (hpoly : qpoly poly=roundOracleTerm(sp,columns,c,eta,coefficients,base,9#u32))
    (running : aspis_core.field.QM31)
    (heval : aspis_core.state_only_sumcheck.evaluate_state_only_polynomial poly point[9]! =ok running)
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (success : host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error.call_mut digest fn commit
      (columns,self,c,eta,coefficients) point=ok (.Ok out,captureOut)) :
    host_sumcheck.prove_sumcheck_loop.body digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit)
      transcript output (columns,self,c,eta,coefficients) point running 10#u32=
      ok (.done (.Ok (point,running),transcript,output)) := by
  obtain ⟨ec,cv,ev⟩ := host_oracle_polynomial digest fn commit columns self c eta coefficients point out captureOut
    platform mapRow cloneRow sp cpub hsp hcols cpoint clambda cchi ctheta cmu czc ceta cd ca cw
    (selectorLine base 9) (absQM31 point[9]!) epoint success
  have cp9 : CanonQM31 point[9]! := by
    simpa only [Array.getElem!_Nat_eq] using list_get_preserves CanonQM31 point.val cpoint 9 (by rw [point.property]; decide)
  obtain ⟨cr,er⟩ := evaluate_polynomial_exact platform poly point[9]! running cpoly cp9 heval
  rw [hpoly,last_round_polynomial] at er
  exact terminal_check_succeeds digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit)
    transcript output point running out 10#u32 (columns,self,c,eta,coefficients) captureOut (by decide) cr cv (ev.trans er.symm) success

#print axioms last_round_terminal_check
end I3
