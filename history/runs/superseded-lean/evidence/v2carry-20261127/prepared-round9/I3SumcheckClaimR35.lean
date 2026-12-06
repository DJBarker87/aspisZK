import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import I3SumcheckComplete
import I3InitialClaim
import I3SumcheckHonest
import I3SumcheckCompleteR35
import I3FeeBundlesS7
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- Item (c) with item (a) attached: the emitted initial claim (row mask sum plus 512 side folds)
is the first round polynomial's endpoint sum once the eta-scaled terminal cube sum vanishes
(`hterm`, item (b)); then the emitted `prove_sumcheck` returns Ok on the honest oracle. -/
theorem prove_sumcheck_from_claim_r35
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
    (honest : SumcheckHonest digest fn commit columns self c eta coefficients 10 0#u32 transcript output
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO)) :
    ∃ pointF runningF transcriptF outputF,
      host_sumcheck.prove_sumcheck digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit)
        transcript output s2 (columns,self,c,eta,coefficients)=
        ok (.Ok (pointF,runningF),transcriptF,outputF) ∧
      (∀ q ∈ pointF.val, CanonQM31 q) ∧ CanonQM31 runningF ∧
      ∃ base : Nat → QM31Exact,
        (∀ i, i < 10 → (selectorLine base 9 i).eval (absQM31 pointF[9]!)=absQM31 pointF[i]!) ∧
        absQM31 runningF=(roundOracleTerm(sp,columns,c,eta,coefficients,base,9#u32)).eval (absQM31 pointF[9]!) := by
  obtain ⟨cs2,es2⟩ := initial_claim_arithmetic platform columns hcols coefficients cd total q0 q1 q2 q3 s1 s2
    htotal hf0 hm0 ha0 hf1 hm1 ha1
  have hcube := round0_cube_sum platform columns hcols c eta coefficients sp
    (fun i => absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!) total htotal
  rw [hterm,mul_zero,add_zero] at hcube
  exact prove_sumcheck_complete_r35 digest fn commit columns self c eta coefficients platform mapRow cloneRow sp cpub hsp
    hcols clambda cchi ctheta cmu czc ceta cd ca cw transcript output s2 cs2 (es2.trans hcube.symm) honest

#print axioms prove_sumcheck_from_claim_r35
end I3
