import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import I3SumcheckLoopG
import I3SumcheckHonest
import I3SumcheckLoopGR35
import I3FeeBundlesS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- Item (c): the emitted `prove_sumcheck` returns Ok for the honest oracle, given the initial claim
equals the cube sum of the complete oracle (the identity items (a) and (b) supply) and the listed
successful non-boundary calls of this one execution.  Every Boundary equality and the Terminal
equality are derived; the final point is canonical and the final running sum is the last round
polynomial at the last challenge, with the final point read through the same coordinate lines. -/
theorem prove_sumcheck_complete_r35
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
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31) (cclaim : CanonQM31 initial_claim)
    (eclaim : absQM31 initial_claim=
      (roundOracleTerm(sp,columns,c,eta,coefficients,
        (fun i => absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!),0#u32)).eval 0+
      (roundOracleTerm(sp,columns,c,eta,coefficients,
        (fun i => absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!),0#u32)).eval 1)
    (honest : SumcheckHonest digest fn commit columns self c eta coefficients 10 0#u32 transcript output
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO)) :
    ∃ pointF runningF transcriptF outputF,
      host_sumcheck.prove_sumcheck digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit)
        transcript output initial_claim (columns,self,c,eta,coefficients)=
        ok (.Ok (pointF,runningF),transcriptF,outputF) ∧
      (∀ q ∈ pointF.val, CanonQM31 q) ∧ CanonQM31 runningF ∧
      ∃ base : Nat → QM31Exact,
        (∀ i, i < 10 → (selectorLine base 9 i).eval (absQM31 pointF[9]!)=absQM31 pointF[i]!) ∧
        absQM31 runningF=(roundOracleTerm(sp,columns,c,eta,coefficients,base,9#u32)).eval (absQM31 pointF[9]!) := by
  obtain ⟨pF,rF,tF,oF,hloop,hfin⟩ := sumcheck_loop_generic_r35 digest fn commit columns self c eta coefficients
    platform mapRow cloneRow sp cpub hsp hcols clambda cchi ctheta cmu czc ceta cd ca cw
    (fun base round => roundOracleTerm(sp,columns,c,eta,coefficients,base,round)) (fun _ _ => rfl)
    10 0#u32 transcript output (Array.repeat 10#usize aspis_core.field.QM31.ZERO) initial_claim
    (by decide) (I1.array_repeat_preserves CanonQM31 _ _ qm31_zero_canon) cclaim
    (fun h => absurd h (by decide)) (fun _ => eclaim) honest
  exact ⟨pF,rF,tF,oF,hloop,hfin⟩

#print axioms prove_sumcheck_complete_r35
end I3
