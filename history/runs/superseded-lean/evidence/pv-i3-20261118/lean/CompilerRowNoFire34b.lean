import CompilerRowNoFire34a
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

/-! Polynomial-free decompositions of the emitted `prove_round` and of one `prove_sumcheck_loop` iteration, in REACHED
form: each only restates what the successful return of the call says about its own earlier steps. -/

/-- `prove_round` after the boundary test returned `false`: it is the native tail.  This is
`prove_round_after_boundary` with the test result `ne q running = ok false` as the hypothesis instead of `q = running`. -/
theorem prove_round_after_check34 {H F : Type} (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F (Array aspis_core.field.QM31 10#usize)
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (point point1 : Array aspis_core.field.QM31 10#usize) (round : U32) (oracle oracle1 : F)
    (running q : aspis_core.field.QM31) (samples polynomial : Array aspis_core.field.QM31 28#usize)
    (hs : host_sumcheck.round_values inst point round oracle=ok (.Ok samples,point1,oracle1))
    (hi : host_sumcheck.interpolate samples=ok polynomial)
    (hb : aspis_core.state_only_sumcheck.state_only_boundary_sum polynomial=ok q)
    (hne : core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q running=ok false) :
    host_sumcheck.prove_round digest inst transcript output point running round oracle=
      nativeProveRoundTail digest inst transcript output point1 round oracle1 polynomial := by
  simp only [host_sumcheck.prove_round,hs,hi,hb,hne,Aeneas.Std.uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,Bool.false_eq_true,ite_false,lift]
  unfold nativeProveRoundTail
  simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,
    Aeneas.Std.uncurry,bind_tc_eq,bind_ok]
  apply congrArg (Std.bind _)
  funext wide
  apply congrArg (Std.bind _)
  funext bytes
  apply congrArg (Std.bind _)
  funext record
  cases record with
  | Err e => simp [bind_tc_eq,bind_ok,core.convert.FromSame.from]
  | Ok wire =>
    simp only [bind_tc_eq,bind_ok]
    apply congrArg (Std.bind _)
    funext pair
    rcases pair with ⟨r,transcript1⟩
    cases r with
    | Err e => simp [bind_tc_eq,bind_ok,core.convert.FromSame.from]
    | Ok challenge =>
      simp only [Aeneas.Std.uncurry,bind_tc_eq,bind_ok]
      apply congrArg (Std.bind _)
      funext point2
      apply congrArg (Std.bind _)
      funext checked
      cases checked with
      | Err e => simp [bind_tc_eq,bind_ok,core.convert.FromSame.from]
      | Ok unit => simp only [bind_tc_eq,bind_ok]

/-- REACHED form for `prove_round`: if it returned `Ok`, then the round values call returned `Ok`, the interpolation
and the boundary sum succeeded, the boundary test (`Err Boundary round` site) evaluated to `false`, and the rest is the
native tail with the same results. -/
theorem prove_round_ok34 {H F : Type} (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F (Array aspis_core.field.QM31 10#usize)
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript t1 : r1_wire.SemanticTranscript H) (output o1 : alloc.vec.Vec U8)
    (point p1 : Array aspis_core.field.QM31 10#usize) (round : U32) (oracle or1 : F)
    (running val : aspis_core.field.QM31)
    (h : host_sumcheck.prove_round digest inst transcript output point running round oracle=
      ok (.Ok val,t1,o1,p1,or1)) :
    ∃ samples pointOut oracleOut polynomial q,
      host_sumcheck.round_values inst point round oracle=ok (.Ok samples,pointOut,oracleOut) ∧
      host_sumcheck.interpolate samples=ok polynomial ∧
      aspis_core.state_only_sumcheck.state_only_boundary_sum polynomial=ok q ∧
      core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q running=ok false ∧
      nativeProveRoundTail digest inst transcript output pointOut round oracleOut polynomial=
        ok (.Ok val,t1,o1,p1,or1) := by
  have h' := h
  unfold host_sumcheck.prove_round at h
  obtain ⟨⟨r0, point1, oracle1⟩, hs, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf0, hcf0, h⟩ := I1.bind_returns _ _ _ h
  rcases r0 with values | err0
  swap
  · exfalso
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf0
    have e2 := Result.ok_injective hcf0
    subst e2
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, bind_ok, bind_tc_ok] at h
    have e3 := Result.ok_injective h
    simp only [Prod.mk.injEq] at e3
    cases e3.1
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf0
  have e2 := Result.ok_injective hcf0
  subst e2
  dsimp only at h
  obtain ⟨poly, hi, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨q, hb, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b, hbne, h⟩ := I1.bind_returns _ _ _ h
  cases b
  · have hne : core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q running=ok false := hbne
    have heq := prove_round_after_check34 digest inst transcript output point point1 round oracle oracle1 running q
      values poly hs hi hb hne
    exact ⟨values, point1, oracle1, poly, q, hs, hi, hb, hne, heq.symm.trans h'⟩
  · exfalso
    simp only [ite_true, lift, bind_ok, bind_tc_ok] at h
    have e3 := Result.ok_injective h
    simp only [Prod.mk.injEq] at e3
    cases e3.1

/-- One `cont` iteration of the emitted loop body: the round is below ten, the successor round is `round + 1`
(wrapping), and the iteration's `prove_round` returned `Ok` with the new running value. -/
theorem body_cont34 {H F : Type} (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F (Array aspis_core.field.QM31 10#usize)
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript t' : r1_wire.SemanticTranscript H) (output o' : alloc.vec.Vec U8) (oracle or' : F)
    (point p' : Array aspis_core.field.QM31 10#usize) (running r' : aspis_core.field.QM31) (round rd' : U32)
    (h : host_sumcheck.prove_sumcheck_loop.body digest inst transcript output oracle point running round=
      ok (.cont (t',o',or',p',r',rd'))) :
    round.val < 10 ∧ rd'=U32.wrapping_add round 1#u32 ∧
      host_sumcheck.prove_round digest inst transcript output point running round oracle=
        ok (.Ok r',t',o',p',or') := by
  unfold host_sumcheck.prove_sumcheck_loop.body at h
  by_cases hr : round.val < 10
  · have hr' : round < 10#u32 := hr
    simp only [hr', ite_true] at h
    obtain ⟨⟨r, t1, o1, p1, or1⟩, hprove, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
    rcases r with val | err
    swap
    · exfalso
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      have e2 := Result.ok_injective hcf
      subst e2
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok, bind_tc_ok] at h
      have e3 := Result.ok_injective h
      cases e3
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have e2 := Result.ok_injective hcf
    subst e2
    dsimp only at h
    simp only [lift, bind_ok] at h
    have e3 := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e3
    obtain ⟨e1t, e1o, e1c, e1p, e1r, e1n⟩ := e3
    subst e1t e1o e1c e1p e1r e1n
    exact ⟨hr, rfl, hprove⟩
  · exfalso
    have hr' : ¬ round < 10#u32 := hr
    simp only [hr', ite_false] at h
    obtain ⟨⟨r, _⟩, hcall, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
    rcases r with val | err
    · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      have e2 := Result.ok_injective hcf
      subst e2
      dsimp only at h
      obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
      split at h <;> (have e3 := Result.ok_injective h; cases e3)
    · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      have e2 := Result.ok_injective hcf
      subst e2
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok, bind_tc_ok] at h
      have e3 := Result.ok_injective h
      cases e3

/-- The final (round ten) iteration returned `done (Ok ..)`: the round is not below ten, the oracle call returned `Ok`
(the terminal test, site `Err Terminal`, was passed), and the final point and running sum are the current ones. -/
theorem body_done_ok34 {H F : Type} (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F (Array aspis_core.field.QM31 10#usize)
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript t' : r1_wire.SemanticTranscript H) (output o' : alloc.vec.Vec U8) (oracle : F)
    (point pF : Array aspis_core.field.QM31 10#usize) (running rF : aspis_core.field.QM31) (round : U32)
    (h : host_sumcheck.prove_sumcheck_loop.body digest inst transcript output oracle point running round=
      ok (.done (.Ok (pF,rF),t',o'))) :
    ¬ round.val < 10 ∧ (∃ out oracleOut, inst.call_mut oracle point=ok (.Ok out,oracleOut)) ∧
      pF=point ∧ rF=running ∧ t'=transcript ∧ o'=output := by
  unfold host_sumcheck.prove_sumcheck_loop.body at h
  by_cases hr : round.val < 10
  · exfalso
    have hr' : round < 10#u32 := hr
    simp only [hr', ite_true] at h
    obtain ⟨⟨r, t1, o1, p1, or1⟩, hprove, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
    rcases r with val | err
    · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      have e2 := Result.ok_injective hcf
      subst e2
      dsimp only at h
      simp only [lift, bind_ok] at h
      have e3 := Result.ok_injective h
      cases e3
    · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      have e2 := Result.ok_injective hcf
      subst e2
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok, bind_tc_ok] at h
      have e3 := Result.ok_injective h
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e3
      cases e3.1
  · have hr' : ¬ round < 10#u32 := hr
    simp only [hr', ite_false] at h
    obtain ⟨⟨r, oc⟩, hcall, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
    rcases r with val | err
    · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      have e2 := Result.ok_injective hcf
      subst e2
      dsimp only at h
      obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
      cases b
      · simp only [Bool.false_eq_true, ite_false] at h
        have e3 := Result.ok_injective h
        simp only [ControlFlow.done.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at e3
        obtain ⟨⟨e1, e2⟩, e3, e4⟩ := e3
        subst e1 e2 e3 e4
        exact ⟨hr, ⟨val, oc, hcall⟩, rfl, rfl, rfl, rfl⟩
      · simp only [ite_true] at h
        have e3 := Result.ok_injective h
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e3
        cases e3.1
    · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      have e2 := Result.ok_injective hcf
      subst e2
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok, bind_tc_ok] at h
      have e3 := Result.ok_injective h
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e3
      cases e3.1

#print axioms prove_round_after_check34
#print axioms prove_round_ok34
#print axioms body_cont34
#print axioms body_done_ok34
end I3
