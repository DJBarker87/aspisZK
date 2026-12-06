import I3SumcheckRoundStep
import I3FeeBundlesS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- Final loop iteration (round 10): the terminal equality check passes when the running sum is the
last round polynomial at the last challenge and the oracle call at the final point succeeded. -/
theorem sumcheck_terminal_step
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
    (base : Nat → QM31Exact) (round : U32) (hround : ¬round < 10#u32)
    (epoint : ∀ i, i < 10 → (selectorLine base 9 i).eval (absQM31 point[9]!)=absQM31 point[i]!)
    (running : aspis_core.field.QM31) (cr : CanonQM31 running)
    (er : absQM31 running=(roundOracleTerm(sp,columns,c,eta,coefficients,base,9#u32)).eval (absQM31 point[9]!))
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (success : host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error.call_mut digest fn commit
      (columns,self,c,eta,coefficients) point=ok (.Ok out,captureOut)) :
    host_sumcheck.prove_sumcheck_loop.body digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit)
      transcript output (columns,self,c,eta,coefficients) point running round=
      ok (.done (.Ok (point,running),transcript,output)) := by
  obtain ⟨ec,cv,ev⟩ := host_oracle_polynomial digest fn commit columns self c eta coefficients point out captureOut
    platform mapRow cloneRow sp cpub hsp hcols cpoint clambda cchi ctheta cmu czc ceta cd ca cw
    (selectorLine base 9) (absQM31 point[9]!) epoint success
  rw [last_round_polynomial] at er
  exact terminal_check_succeeds digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit)
    transcript output point running out round (columns,self,c,eta,coefficients) captureOut hround cr cv (ev.trans er.symm) success

/-- Per-execution description of the successful non-boundary calls of the remaining rounds.  Every
equation is about the one execution; the Boundary and Terminal equality checks are NOT listed,
they are consequences of the running-sum invariant. -/
def SumcheckHonest {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (columns : QColumns) (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) :
    Nat → U32 → r1_wire.SemanticTranscript H → alloc.vec.Vec U8 →
      Array aspis_core.field.QM31 10#usize → Prop
  | 0, _, _, _, point => ∃ out captureOut,
      host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error.call_mut digest fn commit
        (columns,self,c,eta,coefficients) point=ok (.Ok out,captureOut)
  | n+1, round, transcript, output, point => ∃ pointOut values coefficientsOut boundary captureOut
      transcript' output' point' running',
      host_sumcheck.round_values (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) point round
        (columns,self,c,eta,coefficients)=ok (.Ok values,pointOut,captureOut) ∧
      host_sumcheck.interpolate values=ok coefficientsOut ∧
      aspis_core.state_only_sumcheck.state_only_boundary_sum coefficientsOut=ok boundary ∧
      nativeProveRoundTail digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit)
        transcript output pointOut round captureOut coefficientsOut=ok (.Ok running',transcript',output',point',captureOut) ∧
      (∀ wire challenge, r1_wire.SemanticTranscript.semantic digest transcript
        (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) (alloc.vec.Vec.deref wire)=ok (.Ok challenge,transcript') →
        CanonQM31 challenge) ∧
      SumcheckHonest digest fn commit columns self c eta coefficients n (U32.wrapping_add round 1#u32)
        transcript' output' point'

theorem loop_cont_step6 {α β : Type} (body : α → Result (ControlFlow α β))
    (x y : α) (z : Result β) (h : body x = ok (.cont y))
    (rest : loop body y = z) : loop body x = z := by
  unfold loop
  rw [h]
  simpa only [bind_tc_eq,bind_ok] using rest

theorem loop_done_step6 {α β : Type} (body : α → Result (ControlFlow α β))
    (x : α) (y : β) (h : body x = ok (.done y)) : loop body x = ok y := by
  unfold loop
  rw [h]
  simp only [bind_tc_eq,bind_ok]

#print axioms sumcheck_terminal_step
#print axioms loop_cont_step6
#print axioms loop_done_step6
end I3
