import CompilerRowNoFire34d
import I3SumcheckClaim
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

/-- One unfolding of the emitted loop, read backwards: if the loop returned `ok y`, the body either continued to a
state whose loop returned the same `y`, or finished with `y`. -/
theorem loop_inv34 {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (y : β)
    (h : loop body x = ok y) :
    (∃ x', body x = ok (.cont x') ∧ loop body x' = ok y) ∨ body x = ok (.done y) := by
  unfold loop at h
  obtain ⟨cf, hb, h⟩ := I1.bind_returns _ _ _ h
  cases cf with
  | cont x' =>
    simp only [bind_tc_eq, bind_ok] at h
    exact Or.inl ⟨x', hb, h⟩
  | done b =>
    simp only [bind_tc_eq, bind_ok] at h
    have e := Result.ok_injective h
    subst e
    exact Or.inr hb

/-- The initial state of the emitted `prove_sumcheck` (zero point, the emitted initial claim) satisfies `SumInv34`:
this is where items (a) and (b) enter (`hterm` is the terminal cube sum). -/
theorem initial_inv34
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (columns : QColumns) (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (platform : I1.PlatformWord64) (mapRow : StdArrayMapPointwise19) (cloneRow : StdRangeCloneUsize19)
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
    : SumInv34 digest fn commit columns self c eta coefficients P (Array.repeat 10#usize aspis_core.field.QM31.ZERO) s2 0#u32 := by
  obtain ⟨cs2,es2⟩ := initial_claim_arithmetic platform columns hcols coefficients cd total q0 q1 q2 q3 s1 s2
    htotal hf0 hm0 ha0 hf1 hm1 ha1
  have hcube := round0_cube_sum platform columns hcols c eta coefficients sp
    (fun i => absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!) total htotal
  rw [hterm,mul_zero,add_zero] at hcube
  have eclaim := es2.trans hcube.symm
  refine ⟨by decide, I1.array_repeat_preserves CanonQM31 _ _ qm31_zero_canon, cs2, ?_, fun h => absurd h (by decide)⟩
  intro _ pointOut values oracleOut _
  rw [hP (fun i => absQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO)[i]!) 0#u32]
  exact eclaim

/-- COMPLETENESS AT THE CHECK SITES for the emitted loop: from the emitted initial claim (no later call is assumed
to succeed), at EVERY state reachable by `cont` iterations, the `Err Boundary round` test (round < 10) is false whenever it
is reached, and the `Err Terminal` test (round 10) is false whenever it is reached.  On every randomness: the statement
quantifies over arbitrary challenges, columns and transcript. -/
theorem sumcheck_nofire34
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (columns : QColumns) (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (platform : I1.PlatformWord64) (mapRow : StdArrayMapPointwise19) (cloneRow : StdRangeCloneUsize19)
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
    (x : LoopState34 H T1 T2)
    (hx : Relation.ReflTransGen (Step34 digest fn commit)
      (transcript, output, (columns,self,c,eta,coefficients), Array.repeat 10#usize aspis_core.field.QM31.ZERO, s2, 0#u32) x) :
    (x.2.2.2.2.2.val < 10 → ∀ (values : Array aspis_core.field.QM31 28#usize) (pointOut : Array aspis_core.field.QM31 10#usize)
      (oracleOut : host_semantic.build_with_helper_mode.closure_3 H T1 T2)
      (poly : Array aspis_core.field.QM31 28#usize) (q : aspis_core.field.QM31),
      host_sumcheck.round_values (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) x.2.2.2.1 x.2.2.2.2.2 (columns,self,c,eta,coefficients)=ok (.Ok values,pointOut,oracleOut) →
      host_sumcheck.interpolate values=ok poly →
      aspis_core.state_only_sumcheck.state_only_boundary_sum poly=ok q →
      q=x.2.2.2.2.1 ∧
        core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q x.2.2.2.2.1=ok false ∧
        host_sumcheck.prove_round digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 (columns,self,c,eta,coefficients)=
          nativeProveRoundTail digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) x.1 x.2.1 pointOut x.2.2.2.2.2 oracleOut poly) ∧
    (¬ x.2.2.2.2.2.val < 10 → ∀ (out : aspis_core.field.QM31) (oracleOut : host_semantic.build_with_helper_mode.closure_3 H T1 T2),
      host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error.call_mut digest fn commit
        (columns,self,c,eta,coefficients) x.2.2.2.1=ok (.Ok out,oracleOut) →
      host_sumcheck.prove_sumcheck_loop.body digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) x.1 x.2.1 (columns,self,c,eta,coefficients) x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2=
        ok (.done (.Ok (x.2.2.2.1,x.2.2.2.2.1),x.1,x.2.1))) := by
  have hinit := initial_inv34 digest fn commit columns self c eta coefficients platform mapRow cloneRow sp cpub hsp hcols
    clambda cchi ctheta cmu czc ceta cd ca cw (fun base round => roundOracleTerm(sp,columns,c,eta,coefficients,base,round))
    (fun _ _ => rfl) transcript output total q0 q1 q2 q3 s1 s2 htotal hf0 hm0 ha0 hf1 hm1 ha1 hterm
  obtain ⟨ho, hinv⟩ := reach_inv34 digest fn commit columns self c eta coefficients platform mapRow cloneRow sp cpub hsp
    hcols clambda cchi ctheta cmu czc ceta cd ca cw (fun base round => roundOracleTerm(sp,columns,c,eta,coefficients,base,round))
    (fun _ _ => rfl) (transcript, output, (columns,self,c,eta,coefficients), Array.repeat 10#usize aspis_core.field.QM31.ZERO, s2, 0#u32)
    ⟨rfl, hinit⟩ x hx
  obtain ⟨t, o, orc, p, r, rd⟩ := x
  dsimp only at ho hinv ⊢
  subst ho
  refine ⟨?_, ?_⟩
  · intro hr values pointOut oracleOut poly q hs hi hb
    exact boundary_site34 digest fn commit columns self c eta coefficients platform mapRow cloneRow sp cpub hsp hcols
      clambda cchi ctheta cmu czc ceta cd ca cw (fun base round => roundOracleTerm(sp,columns,c,eta,coefficients,base,round))
      (fun _ _ => rfl) t o p r rd hinv hr values pointOut oracleOut poly q hs hi hb
  · intro hr out oracleOut hcall
    exact terminal_site34 digest fn commit columns self c eta coefficients platform mapRow cloneRow sp cpub hsp hcols
      clambda cchi ctheta cmu czc ceta cd ca cw (fun base round => roundOracleTerm(sp,columns,c,eta,coefficients,base,round))
      (fun _ _ => rfl) t o p r rd hinv hr out oracleOut hcall

#print axioms loop_inv34
#print axioms initial_inv34
#print axioms sumcheck_nofire34
end I3
