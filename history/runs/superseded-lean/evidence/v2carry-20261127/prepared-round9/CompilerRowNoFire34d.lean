import CompilerRowNoFire34c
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

/-- The state of the emitted `prove_sumcheck` loop (transcript, output, oracle, point, running sum, round). -/
abbrev LoopState34 (H T1 T2 : Type) : Type :=
  r1_wire.SemanticTranscript H × alloc.vec.Vec U8 × host_semantic.build_with_helper_mode.closure_3 H T1 T2 ×
    Array aspis_core.field.QM31 10#usize × aspis_core.field.QM31 × U32

/-- One `cont` iteration of the emitted loop body. -/
def Step34 {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2) (x y : LoopState34 H T1 T2) : Prop :=
  host_sumcheck.prove_sumcheck_loop.body digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 =
    ok (.cont y)

/-- REACHED invariant: every state reachable by `cont` iterations from a state satisfying `SumInv34` keeps the oracle
tuple and satisfies `SumInv34`.  No later call is assumed to succeed. -/
theorem reach_inv34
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
    (x0 : LoopState34 H T1 T2)
    (h0 : x0.2.2.1=(columns,self,c,eta,coefficients) ∧
      SumInv34 digest fn commit columns self c eta coefficients P x0.2.2.2.1 x0.2.2.2.2.1 x0.2.2.2.2.2)
    (x : LoopState34 H T1 T2) (hx : Relation.ReflTransGen (Step34 digest fn commit) x0 x) :
    x.2.2.1=(columns,self,c,eta,coefficients) ∧
      SumInv34 digest fn commit columns self c eta coefficients P x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  induction hx with
  | refl => exact h0
  | tail hab hbc ih =>
    rename_i b c'
    obtain ⟨t, o, orc, p, r, rd⟩ := b
    obtain ⟨t', o', orc', p', r', rd'⟩ := c'
    obtain ⟨ho, hinv⟩ := ih
    dsimp only at ho hinv
    subst ho
    unfold Step34 at hbc
    dsimp only at hbc
    exact sumcheck_inv_step34 digest fn commit columns self c eta coefficients platform mapRow cloneRow sp cpub hsp
      hcols clambda cchi ctheta cmu czc ceta cd ca cw P hP t o p r rd hinv t' o' orc' p' r' rd' hbc

/-- CHECK SITE `Err Boundary round` (round below ten), at the site: if the round values call returned `Ok`, the
interpolation and the boundary sum succeeded, then the tested boundary sum EQUALS the running sum, so the emitted test
`q != running` is `false` and `prove_round` is the native tail.  Holds at every state satisfying `SumInv34`. -/
theorem boundary_site34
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
    (point : Array aspis_core.field.QM31 10#usize) (running : aspis_core.field.QM31) (round : U32)
    (hinv : SumInv34 digest fn commit columns self c eta coefficients P point running round)
    (hr : round.val < 10)
    (values : Array aspis_core.field.QM31 28#usize) (pointOut : Array aspis_core.field.QM31 10#usize)
    (oracleOut : host_semantic.build_with_helper_mode.closure_3 H T1 T2)
    (poly : Array aspis_core.field.QM31 28#usize) (q : aspis_core.field.QM31)
    (hs : host_sumcheck.round_values (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) point round (columns,self,c,eta,coefficients)=ok (.Ok values,pointOut,oracleOut))
    (hi : host_sumcheck.interpolate values=ok poly)
    (hb : aspis_core.state_only_sumcheck.state_only_boundary_sum poly=ok q) :
    q=running ∧
      core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q running=ok false ∧
      host_sumcheck.prove_round digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) transcript output point running round (columns,self,c,eta,coefficients)=
        nativeProveRoundTail digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) transcript output pointOut round oracleOut poly := by
  obtain ⟨hle, cpoint, cr, hcond, hterm⟩ := hinv
  have er : absQM31 running=(roundOracleTerm(sp,columns,c,eta,coefficients,(fun i => absQM31 point[i]!),round)).eval 0+
      (roundOracleTerm(sp,columns,c,eta,coefficients,(fun i => absQM31 point[i]!),round)).eval 1 := by
    rw [← hP]
    exact hcond hr pointOut values oracleOut hs
  obtain ⟨polyEq, boundaryEq, tailEq⟩ := fixed_round_boundary digest fn commit columns self c eta coefficients point oracleOut
    platform mapRow cloneRow sp cpub hsp hcols cpoint clambda cchi ctheta cmu czc ceta cd ca cw
    (fun i => absQM31 point[i]!) round hr (fun i _ => rfl) pointOut values poly hi transcript output running q cr er hb hs
  subst boundaryEq
  exact ⟨rfl, qm31_ne_self q, tailEq⟩

/-- CHECK SITE `Err Terminal` (round ten), at the site: if the oracle call at the final point returned `Ok`, the emitted
terminal test passes and the iteration is `done (Ok (point, running))`.  Holds at every state satisfying `SumInv34`
whose round is not below ten. -/
theorem terminal_site34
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
    (point : Array aspis_core.field.QM31 10#usize) (running : aspis_core.field.QM31) (round : U32)
    (hinv : SumInv34 digest fn commit columns self c eta coefficients P point running round)
    (hr : ¬ round.val < 10)
    (out : aspis_core.field.QM31) (oracleOut : host_semantic.build_with_helper_mode.closure_3 H T1 T2)
    (hcall : host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error.call_mut digest fn commit
      (columns,self,c,eta,coefficients) point=ok (.Ok out,oracleOut)) :
    host_sumcheck.prove_sumcheck_loop.body digest (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) transcript output (columns,self,c,eta,coefficients) point running round=
      ok (.done (.Ok (point,running),transcript,output)) := by
  obtain ⟨hle, cpoint, cr, hcond, hterm⟩ := hinv
  have h10 : round.val = 10 := by omega
  obtain ⟨base, epoint, er⟩ := hterm h10
  have er' : absQM31 running=(roundOracleTerm(sp,columns,c,eta,coefficients,base,9#u32)).eval (absQM31 point[9]!) := by
    rw [← hP]
    exact er
  exact sumcheck_terminal_step digest fn commit columns self c eta coefficients point out oracleOut
    platform mapRow cloneRow sp cpub hsp hcols cpoint clambda cchi ctheta cmu czc ceta cd ca cw
    base round hr epoint running cr er' transcript output hcall

#print axioms reach_inv34
#print axioms boundary_site34
#print axioms terminal_site34
end I3
