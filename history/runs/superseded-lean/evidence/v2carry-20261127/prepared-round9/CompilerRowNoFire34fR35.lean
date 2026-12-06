import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import CompilerRowNoFire34e
import I3SumcheckHonest
import I3SumcheckLoopG
import CompilerRowNoFire34cR35
import I3FeeBundlesS7
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The per-execution description `SumcheckHonest` of the successful non-boundary calls is a CONSEQUENCE of the loop's
own `Ok` return and the loop invariant: every call it lists was made, and returned, in the run that returned `Ok`. -/
theorem honest_of_ok34_r35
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
    (n : Nat) (pF : Array aspis_core.field.QM31 10#usize) (rF : aspis_core.field.QM31)
    (tF : r1_wire.SemanticTranscript H) (oF : alloc.vec.Vec U8) :
    ∀ (round : U32) (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
      (point : Array aspis_core.field.QM31 10#usize) (running : aspis_core.field.QM31),
    round.val+n=10 →
    SumInv34 digest fn commit columns self c eta coefficients P point running round →
    host_sumcheck.prove_sumcheck_loop digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) transcript output (columns,self,c,eta,coefficients) point running round=
      ok (.Ok (pF,rF),tF,oF) →
    SumcheckHonest digest fn commit columns self c eta coefficients n round transcript output point := by
  induction n with
  | zero =>
    intro round transcript output point running hn hinv hok
    unfold host_sumcheck.prove_sumcheck_loop at hok
    rcases loop_inv34 _ _ _ hok with ⟨x', hb, _⟩ | hb
    · exfalso
      obtain ⟨hr, _, _⟩ := body_cont34 digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) transcript x'.1 output x'.2.1 (columns,self,c,eta,coefficients)
        x'.2.2.1 point x'.2.2.2.1 running x'.2.2.2.2.1 round x'.2.2.2.2.2 hb
      omega
    · obtain ⟨_, ⟨out, oracleOut, hcall⟩, _⟩ := body_done_ok34 digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) transcript tF output oF
        (columns,self,c,eta,coefficients) point pF running rF round hb
      exact ⟨out, oracleOut, hcall⟩
  | succ n ih =>
    intro round transcript output point running hn hinv hok
    unfold host_sumcheck.prove_sumcheck_loop at hok
    rcases loop_inv34 _ _ _ hok with ⟨x', hb, hl⟩ | hb
    · obtain ⟨t', o', orc', p', r', rd'⟩ := x'
      obtain ⟨hr, hrd, hprove⟩ := body_cont34 digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) transcript t' output o' (columns,self,c,eta,coefficients)
        orc' point p' running r' round rd' hb
      subst hrd
      obtain ⟨values, pointOut, oracleOut, poly, q, hs', hi, hbq, hne, htail⟩ := prove_round_ok34 digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit)
        transcript t' output o' point p' round (columns,self,c,eta,coefficients) orc' running r' hprove
      have hor := tail_oracle34 digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) transcript output pointOut round oracleOut poly (.Ok r') t' o' p' orc' htail
      obtain ⟨ecap, hinv'⟩ := sumcheck_inv_step34_r35 digest fn commit columns self c eta coefficients platform mapRow cloneRow sp cpub hsp
        hcols clambda cchi ctheta cmu czc ceta cd ca cw P hP transcript output point running round hinv
        t' o' orc' p' r' (U32.wrapping_add round 1#u32) hb
      subst ecap
      have hR := round_successor_value round hr
      have hrest := ih (U32.wrapping_add round 1#u32) t' o' p' r' (by omega) hinv' (by unfold host_sumcheck.prove_sumcheck_loop; exact hl)
      refine ⟨pointOut, values, poly, q, oracleOut, t', o', p', r', hs', hi, hbq, ?_, ?_, hrest⟩
      · rw [hor] at htail; exact htail
      · intro wire challenge hs
        exact semantic_ok_canon27 digest _ _ _ _ _ hs
    · exfalso
      obtain ⟨hr, _⟩ := body_done_ok34 digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) transcript tF output oF
        (columns,self,c,eta,coefficients) point pF running rF round hb
      omega

#print axioms honest_of_ok34_r35
end I3
