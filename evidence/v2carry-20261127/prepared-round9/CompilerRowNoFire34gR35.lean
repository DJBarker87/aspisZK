import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import CompilerRowNoFire34f
import I3SumcheckHonest
import CompilerRowNoFire34eR35
import CompilerRowNoFire34fR35
import I3SumcheckClaimR35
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

/-- `prove_sumcheck_from_claim_r35` with its `SumcheckHonest` premise DISCHARGED: it is derived from the emitted
`prove_sumcheck` returning `Ok` (`hok`), via the reached-form invariant.  The terminal cube sum `hterm` (item (b)) and
the initial-claim equations are the remaining antecedents; none mentions later calls. -/
theorem prove_sumcheck_corollary34_r35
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
    (total q0 q1 q2 q3 s1 s2 : aspis_core.field.QM31)
    (htotal : host_semantic.rows_mask_sum columns=ok total)
    (hf0 : host_semantic.side_fold coefficients 0#usize=ok q0)
    (hm0 : aspis_core.field.QM31.mul_m31 q0 512#u32=ok q1)
    (ha0 : aspis_core.field.QM31.add total q1=ok s1)
    (hf1 : host_semantic.side_fold coefficients 1#usize=ok q2)
    (hm1 : aspis_core.field.QM31.mul_m31 q2 512#u32=ok q3)
    (ha1 : aspis_core.field.QM31.add s1 q3=ok s2)
    (hterm : (∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp columns c (selectorLine (suffixBase (fun i => absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!) 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 0)+
      ∑ a ∈ Finset.range 512, (actualTerminalPolynomial sp columns c (selectorLine (suffixBase (fun i => absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!) 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a) (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval 1=0)
    (pF : Array aspis_core.field.QM31 10#usize) (rF : aspis_core.field.QM31)
    (tF : r1_wire.SemanticTranscript H) (oF : alloc.vec.Vec U8)
    (hok : host_sumcheck.prove_sumcheck digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) transcript output s2 (columns,self,c,eta,coefficients)=
      ok (.Ok (pF,rF),tF,oF)) :
    (∀ q ∈ pF.val, CanonQM31 q) ∧ CanonQM31 rF ∧
      ∃ base : Nat → QM31Exact,
        (∀ i, i < 10 → (selectorLine base 9 i).eval (absQM31 pF[9]!)=absQM31 pF[i]!) ∧
        absQM31 rF=(roundOracleTerm(sp,columns,c,eta,coefficients,base,9#u32)).eval (absQM31 pF[9]!) := by
  have hinit := initial_inv34_r35 digest fn commit columns self c eta coefficients platform mapRow cloneRow sp cpub hsp hcols
    clambda cchi ctheta cmu czc ceta cd ca cw (fun base round => roundOracleTerm(sp,columns,c,eta,coefficients,base,round))
    (fun _ _ => rfl) transcript output total q0 q1 q2 q3 s1 s2 htotal hf0 hm0 ha0 hf1 hm1 ha1 hterm
  have hloop : host_sumcheck.prove_sumcheck_loop digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) transcript output (columns,self,c,eta,coefficients)
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO) s2 0#u32=ok (.Ok (pF,rF),tF,oF) := by
    unfold host_sumcheck.prove_sumcheck at hok
    simpa only [bind_tc_eq, bind_ok] using hok
  have honest := honest_of_ok34_r35 digest fn commit columns self c eta coefficients platform mapRow cloneRow sp cpub hsp hcols
    clambda cchi ctheta cmu czc ceta cd ca cw (fun base round => roundOracleTerm(sp,columns,c,eta,coefficients,base,round))
    (fun _ _ => rfl) 10 pF rF tF oF 0#u32 transcript output (Array.repeat 10#usize aspis_core.field.QM31.ZERO) s2
    (by decide) hinit hloop
  obtain ⟨pointF, runningF, transcriptF, outputF, hrun, cp, cr, hfin⟩ := prove_sumcheck_from_claim_r35 digest fn commit columns self c eta
    coefficients platform mapRow cloneRow sp cpub hsp hcols clambda cchi ctheta cmu czc ceta cd ca cw transcript output
    total q0 q1 q2 q3 s1 s2 htotal hf0 hm0 ha0 hf1 hm1 ha1 hterm honest
  have e := hok.symm.trans hrun
  simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨⟨e1, e2⟩, _, _⟩ := e
  subst e1 e2
  exact ⟨cp, cr, hfin⟩

#print axioms prove_sumcheck_corollary34_r35
end I3
