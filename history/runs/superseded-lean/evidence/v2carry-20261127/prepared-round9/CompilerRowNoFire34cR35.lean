import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import CompilerRowNoFire34b
import I3SumcheckLoopG
import I3AdjacentRoundValuesR35
import I3SumcheckRoundStepR35
import I3FeeBundlesS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- One `cont` step of the emitted loop body preserves `SumInv34` (the oracle component stays the capture tuple). -/
theorem sumcheck_inv_step34_r35
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (columns : QColumns) (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (platform : I1.PlatformWord64) (mapRow : MapRows35S7) (cloneRow : StdRangeCloneUsize19)
    (sp : DigestPublic) (cpub : DigestPublicCanonicalS7 sp)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic self=ok sp)
    (hcols : ColumnShape columns)
    (clambda : CanonQM31 c.lambda) (cchi : CanonQM31 c.chi) (ctheta : CanonQM31 c.theta)
    (cmu : CanonQM31 c.mu) (czc : ∀ q ∈ c.zc.val, CanonQM31 q)
    (ceta : CanonQM31 eta) (cd : ∀ q ∈ coefficients.val, CanonQM31 q)
    (ca : CanonM31 sp.asset_id) (cw : CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (P : (Nat → QM31Exact) → U32 → Polynomial QM31Exact)
    (hP : ∀ base round, P base round=roundOracleTerm(sp,columns,c,eta,coefficients,base,round))
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (point : Array aspis_core.field.QM31 10#usize) (running : aspis_core.field.QM31) (round : U32)
    (hinv : SumInv34 digest fn commit columns self c eta coefficients P point running round)
    (transcript' : r1_wire.SemanticTranscript H) (output' : alloc.vec.Vec U8)
    (oracle' : host_semantic.build_with_helper_mode.closure_3 H T1 T2)
    (point' : Array aspis_core.field.QM31 10#usize) (running' : aspis_core.field.QM31) (round' : U32)
    (hbody : host_sumcheck.prove_sumcheck_loop.body digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit)
      transcript output (columns,self,c,eta,coefficients) point running round=
      ok (.cont (transcript',output',oracle',point',running',round'))) :
    oracle'=(columns,self,c,eta,coefficients) ∧
    SumInv34 digest fn commit columns self c eta coefficients P point' running' round' := by
  obtain ⟨hle, cpoint, cr, hcond, hterm⟩ := hinv
  have hcanon : ∀ wire challenge, r1_wire.SemanticTranscript.semantic digest transcript
      (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) (alloc.vec.Vec.deref wire)=ok (.Ok challenge,transcript') →
      CanonQM31 challenge := fun wire challenge hs' => semantic_ok_canon27 digest _ _ _ _ _ hs'
  obtain ⟨hr, hround', hprove⟩ := body_cont34 digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) transcript transcript' output output' (columns,self,c,eta,coefficients) oracle' point point' running running' round round' hbody
  subst hround'
  obtain ⟨values, pointOut, oracleOut, poly, q, hs', hi, hb, hne, htail⟩ := prove_round_ok34 digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) transcript transcript' output output' point point' round (columns,self,c,eta,coefficients) oracle' running running' hprove
  have er : absQM31 running=(roundOracleTerm(sp,columns,c,eta,coefficients,(fun i => absQM31 point[i]!),round)).eval 0+
      (roundOracleTerm(sp,columns,c,eta,coefficients,(fun i => absQM31 point[i]!),round)).eval 1 := by
    rw [← hP]
    exact hcond hr pointOut values oracleOut hs'
  have hor := tail_oracle34 digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) transcript output pointOut round oracleOut poly (.Ok running') transcript' output' point' oracle' htail
  subst hor
  obtain ⟨hbody2, ecap, cp', cr', ch, er', eprefix'⟩ := sumcheck_round_step_r35 digest fn commit columns self c eta coefficients
    point oracle' platform mapRow cloneRow sp cpub hsp hcols cpoint clambda cchi ctheta cmu czc ceta cd ca cw
    (fun i => absQM31 point[i]!) round hr (fun i _ => rfl) pointOut values poly hi transcript output running q cr er hb hs'
    transcript' output' point' running' htail hcanon
  have hR := round_successor_value round hr
  refine ⟨ecap, ?_, cp', cr', ?_, ?_⟩
  · omega
  · intro hlt pointOut2 values2 cap2 hsucc2
    have adj := fixed_round_adjacent_r35 digest fn commit columns self c eta coefficients point' cap2
      platform mapRow cloneRow sp cpub hsp hcols cp' clambda cchi ctheta cmu czc ceta cd ca cw
      (fun i => absQM31 point[i]!) (fun i => absQM31 point'[i]!) ch round (U32.wrapping_add round 1#u32)
      (by omega) hR (sumcheck_prefix_step (fun i => absQM31 point[i]!) ch round (U32.wrapping_add round 1#u32) hR
        point point' eprefix') (fun i _ => rfl) pointOut2 values2 hsucc2
    rw [hP (fun i => absQM31 point'[i]!) (U32.wrapping_add round 1#u32)]
    exact er'.trans adj.symm
  · intro h10
    have h9 : round = 9#u32 := UScalar.eq_of_val_eq (by
      have : round.val = 9 := by omega
      exact this.trans (show (9:Nat) = (9#u32).val from rfl))
    obtain ⟨base2, e1, e2⟩ := sumcheck_terminal_invariant sp columns c eta coefficients (fun i => absQM31 point[i]!) round
      h9 point' running' ch er' eprefix'
    refine ⟨base2, e1, ?_⟩
    rw [hP base2 9#u32]
    exact e2

#print axioms sumcheck_inv_step34_r35
end I3
