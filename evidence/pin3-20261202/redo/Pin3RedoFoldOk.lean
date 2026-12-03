import Pin3FoldProveFull
import Pin3RedoPointClaims
import Pin3RedoCompose
import Pin3RedoRoundPoly
import CompilerRowWire27cm
import I3FixedRoundDegree

set_option maxRecDepth 32768
set_option maxHeartbeats 400000

noncomputable section
namespace Pin3Redo
open Aeneas Aeneas.Std Result ProverAspis Pin3Fold

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section FoldOkInternal
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

attribute [local irreducible] I3.assembledCompositionPolynomial I3.completeCompositionPolynomial
  I3.completeTerminalPolynomial I3.selectedMaskPolynomial I3.extraPolynomial
  I3.actualMaskPolynomial I3.actualTerminalPolynomial I3.actualExtraPolynomial I3.extraSidePolynomial
  hostEvalCompose

private lemma loop_inv_ok {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (y : β)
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

private lemma qm31_eq_of_ne_false (a b : aspis_core.field.QM31)
    (h : core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 a b = ok false) :
    a = b := by
  unfold core.cmp.PartialEq.ne.trait_default at h
  obtain ⟨eqb, heqb, h⟩ := I1.bind_returns _ _ _ h
  change aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq a b = ok eqb at heqb
  rw [qm31_eq_spec] at heqb
  have h1 := Result.ok_injective heqb
  have h2 := Result.ok_injective h
  cases eqb with
  | false => simp at h2
  | true =>
    simp only [decide_eq_true_eq] at h1
    cases a with | mk a0 a1 =>
    cases a0; cases a1
    cases b with | mk b0 b1 =>
    cases b0; cases b1
    simp only at h1
    obtain ⟨e1, e2, e3, e4⟩ := h1
    subst e1; subst e2; subst e3; subst e4; rfl

private lemma array_update_canon (point : Array aspis_core.field.QM31 10#usize) (i : Usize)
    (v : aspis_core.field.QM31) (point' : Array aspis_core.field.QM31 10#usize)
    (cpoint : ∀ c < 10, CanonQM31 point.val[c]!) (cv : CanonQM31 v)
    (hupd : Array.update point i v = ok point') :
    ∀ c < 10, CanonQM31 point'.val[c]! := by
  have hi : i.val < point.val.length := by
    by_contra hge
    simp [Array.update, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hupd
  have hspec : ∃ a', Array.update point i v = ok a' ∧ a'.val = point.val.set i.val v := by
    simp [Array.update, List.getElem?_eq_getElem hi]
  obtain ⟨a', ha', hval⟩ := hspec
  rw [ha'] at hupd
  have e := Result.ok_injective hupd
  subst e
  intro c hc
  have hc' : c < point.val.length := by rw [point.property]; exact hc
  rw [hval]
  by_cases hci : c = i.val
  · subst hci
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hi] using cv
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hci),
      List.getElem?_eq_getElem hc']
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hc'] using cpoint c hc

private lemma folded_sample_sum_loop_preserves
    {F : Type}
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose0 : F)
    (hcap : ∀ claims pt out capOut, inst.call_mut compose0 (claims, pt) = ok (.Ok out, capOut) → capOut = compose0)
    (plain absorbed : Slice aspis_core.field.QM31)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (round remaining : U32) (hrr : round.val + 1 + remaining.val = 10)
    (half flips : Usize) (hhalf : half.val ≤ 512) :
    ∀ (n : Nat) (point : Array aspis_core.field.QM31 10#usize) (value : aspis_core.field.QM31)
      (assignment : Usize) (val : aspis_core.field.QM31)
      (point' : Array aspis_core.field.QM31 10#usize) (compose' : F),
      half.val - assignment.val = n →
      (∀ c < 10, CanonQM31 point.val[c]!) →
      host_sumcheck.folded_sample_sum_loop inst plain absorbed columns point round remaining half flips
        compose0 value assignment = ok (.Ok val, point', compose') →
      compose' = compose0 ∧ (∀ c < 10, CanonQM31 point'.val[c]!) := by
  intro n
  induction n with
  | zero =>
    intro point value assignment val point' compose' hdiff cpoint hloop
    have hge : ¬ (assignment < half) := by
      intro hlt; have : assignment.val < half.val := hlt; omega
    unfold host_sumcheck.folded_sample_sum_loop at hloop
    rcases loop_inv_ok _ _ _ hloop with ⟨x', hb, _⟩ | hb
    · unfold host_sumcheck.folded_sample_sum_loop.body at hb
      simp only [if_neg hge, Result.ok.injEq, reduceCtorEq] at hb
    · unfold host_sumcheck.folded_sample_sum_loop.body at hb
      simp only [if_neg hge, Result.ok.injEq, ControlFlow.done.injEq, Prod.mk.injEq,
        core.result.Result.Ok.injEq] at hb
      obtain ⟨_, rfl, rfl⟩ := hb
      exact ⟨rfl, cpoint⟩
  | succ k ih =>
    intro point value assignment val point' compose' hdiff cpoint hloop
    have hlt : assignment < half := by change assignment.val < half.val; omega
    unfold host_sumcheck.folded_sample_sum_loop at hloop
    rcases loop_inv_ok _ _ _ hloop with ⟨x', hb, hrest⟩ | hb
    · unfold host_sumcheck.folded_sample_sum_loop.body at hb
      simp only [if_pos hlt] at hb
      obtain ⟨point1, hss, cpoint1, _, _⟩ :=
        set_suffix_spec point round remaining assignment hrr cpoint
          (fun c => absQM31 point.val[c]!) (absQM31 point.val[round.val]!)
          (fun _ _ => rfl) rfl
      rw [hss, bind_ok] at hb
      obtain ⟨claims, _, hb⟩ := I1.bind_returns _ _ _ hb
      obtain ⟨pcall, hcall, hb⟩ := I1.bind_returns _ _ _ hb
      rcases pcall with ⟨r, compose1⟩
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at hb
      | Ok v =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at hb
        obtain ⟨value1, _, hb⟩ := I1.bind_returns _ _ _ hb
        obtain ⟨ass1, hass1_eq, hb⟩ := I1.bind_returns _ _ _ hb
        have ex := ControlFlow.cont.inj (Result.ok_injective hb)
        subst ex
        have eass : ass1 = Usize.wrapping_add assignment 1#usize := (by simpa [lift] using hass1_eq : Usize.wrapping_add assignment 1#usize = ass1).symm
        subst eass
        have ec := hcap claims point1 v compose1 hcall
        subst ec
        have hass1 : (Usize.wrapping_add assignment 1#usize).val = assignment.val + 1 := by
          have h1u : (1#usize).val = 1 := rfl
          exact usize_wrapping_add_val assignment 1#usize (by omega)
        exact ih point1 value1 (Usize.wrapping_add assignment 1#usize) val point' compose'
          (by omega) cpoint1 hrest
    · unfold host_sumcheck.folded_sample_sum_loop.body at hb
      simp only [if_pos hlt] at hb
      obtain ⟨point1, hss, _, _, _⟩ :=
        set_suffix_spec point round remaining assignment hrr cpoint
          (fun c => absQM31 point.val[c]!) (absQM31 point.val[round.val]!)
          (fun _ _ => rfl) rfl
      rw [hss, bind_ok] at hb
      obtain ⟨claims, _, hb⟩ := I1.bind_returns _ _ _ hb
      obtain ⟨pcall, _, hb⟩ := I1.bind_returns _ _ _ hb
      rcases pcall with ⟨r, compose1⟩
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at hb
      | Ok v =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at hb
        obtain ⟨value1, _, hb⟩ := I1.bind_returns _ _ _ hb
        obtain ⟨ass1, _, hb⟩ := I1.bind_returns _ _ _ hb
        simp only [Result.ok.injEq, reduceCtorEq] at hb

private lemma folded_round_values_loop_preserves
    {F : Type}
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose0 : F)
    (hcap : ∀ claims pt out capOut, inst.call_mut compose0 (claims, pt) = ok (.Ok out, capOut) → capOut = compose0)
    (tables : host_sumcheck.Folded)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (round remaining : U32) (hrr : round.val + 1 + remaining.val = 10)
    (half flips : Usize) (hhalf : half.val ≤ 512) (flip_sample : Bool) :
    ∀ (n : Nat) (point : Array aspis_core.field.QM31 10#usize)
      (values : Array aspis_core.field.QM31 28#usize) (sample : U32)
      (vals : Array aspis_core.field.QM31 28#usize)
      (point' : Array aspis_core.field.QM31 10#usize) (compose' : F),
      28 - sample.val = n →
      (∀ c < 10, CanonQM31 point.val[c]!) →
      host_sumcheck.folded_round_values_loop inst tables columns point round compose0
        remaining half flips flip_sample values sample = ok (.Ok vals, point', compose') →
      compose' = compose0 ∧ (∀ c < 10, CanonQM31 point'.val[c]!) := by
  intro n
  induction n with
  | zero =>
    intro point values sample vals point' compose' hdiff cpoint hloop
    have hge : ¬ (sample < 28#u32) := by intro hlt; have : sample.val < 28 := hlt; omega
    unfold host_sumcheck.folded_round_values_loop at hloop
    rcases loop_inv_ok _ _ _ hloop with ⟨x', hb, _⟩ | hb
    · unfold host_sumcheck.folded_round_values_loop.body at hb
      simp only [if_neg hge, Result.ok.injEq, reduceCtorEq] at hb
    · unfold host_sumcheck.folded_round_values_loop.body at hb
      simp only [if_neg hge, Result.ok.injEq, ControlFlow.done.injEq, Prod.mk.injEq,
        core.result.Result.Ok.injEq] at hb
      obtain ⟨_, rfl, rfl⟩ := hb
      exact ⟨rfl, cpoint⟩
  | succ k ih =>
    intro point values sample vals point' compose' hdiff cpoint hloop
    have hlt : sample < 28#u32 := by change sample.val < 28; omega
    unfold host_sumcheck.folded_round_values_loop at hloop
    rcases loop_inv_ok _ _ _ hloop with ⟨x', hb, hrest⟩ | hb
    · unfold host_sumcheck.folded_round_values_loop.body at hb
      simp only [if_pos hlt] at hb
      obtain ⟨c0, hc0, hb⟩ := I1.bind_returns _ _ _ hb
      obtain ⟨q0, hq0, hb⟩ := I1.bind_returns _ _ _ hb
      obtain ⟨i0, _, hb⟩ := I1.bind_returns _ _ _ hb
      obtain ⟨point1, hupd, hb⟩ := I1.bind_returns _ _ _ hb
      obtain ⟨plain, _, hb⟩ := I1.bind_returns _ _ _ hb
      obtain ⟨absorbed, _, hb⟩ := I1.bind_returns _ _ _ hb
      obtain ⟨pss, hss, hb⟩ := I1.bind_returns _ _ _ hb
      rcases pss with ⟨r, point2, compose1⟩
      have cq0 : CanonQM31 q0 := by
        unfold aspis_core.field.CM31.from_m31 at hc0
        unfold aspis_core.field.QM31.from_cm31 at hq0
        have ec0 := Result.ok_injective hc0
        have eq0 := Result.ok_injective hq0
        subst ec0; subst eq0
        have hsamp : sample.val < M31P := by unfold M31P; omega
        refine ⟨⟨hsamp, by simp [CanonM31, M31P, aspis_core.field.M31.ZERO]⟩,
                ⟨by simp [CanonM31, M31P, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO],
                 by simp [CanonM31, M31P, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]⟩⟩
      have cpoint1 : ∀ c < 10, CanonQM31 point1.val[c]! :=
        array_update_canon point i0 q0 point1 cpoint cq0 hupd
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at hb
      | Ok v =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at hb
        obtain ⟨i1, _, hb⟩ := I1.bind_returns _ _ _ hb
        obtain ⟨vals1, _, hb⟩ := I1.bind_returns _ _ _ hb
        obtain ⟨s1, hs1eq, hb⟩ := I1.bind_returns _ _ _ hb
        have ex := ControlFlow.cont.inj (Result.ok_injective hb)
        subst ex
        have hs1v : s1 = U32.wrapping_add sample 1#u32 := (by simpa [lift] using hs1eq : U32.wrapping_add sample 1#u32 = s1).symm
        subst hs1v
        unfold host_sumcheck.folded_sample_sum at hss
        obtain ⟨ec1, cpoint2⟩ := folded_sample_sum_loop_preserves inst compose0 hcap _ _ columns
          round remaining hrr half flips hhalf half.val point1 aspis_core.field.QM31.ZERO 0#usize
          v point2 compose1 (by simp) cpoint1 hss
        subst ec1
        have hs1 : (U32.wrapping_add sample 1#u32).val = sample.val + 1 := by
          have h1u : (1#u32).val = 1 := rfl
          exact u32_wrapping_add_val sample 1#u32 (by omega)
        exact ih point2 vals1 (U32.wrapping_add sample 1#u32) vals point' compose' (by omega) cpoint2 hrest
    · unfold host_sumcheck.folded_round_values_loop.body at hb
      simp only [if_pos hlt] at hb
      obtain ⟨c0, _, hb⟩ := I1.bind_returns _ _ _ hb
      obtain ⟨q0, _, hb⟩ := I1.bind_returns _ _ _ hb
      obtain ⟨i0, _, hb⟩ := I1.bind_returns _ _ _ hb
      obtain ⟨point1, _, hb⟩ := I1.bind_returns _ _ _ hb
      obtain ⟨plain, _, hb⟩ := I1.bind_returns _ _ _ hb
      obtain ⟨absorbed, _, hb⟩ := I1.bind_returns _ _ _ hb
      obtain ⟨pss, _, hb⟩ := I1.bind_returns _ _ _ hb
      rcases pss with ⟨r, point2, compose1⟩
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, Result.ok.injEq, ControlFlow.done.injEq, Prod.mk.injEq,
          reduceCtorEq, false_and] at hb
      | Ok v =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at hb
        obtain ⟨i1, _, hb⟩ := I1.bind_returns _ _ _ hb
        obtain ⟨vals1, _, hb⟩ := I1.bind_returns _ _ _ hb
        obtain ⟨s1, _, hb⟩ := I1.bind_returns _ _ _ hb
        simp only [Result.ok.injEq, reduceCtorEq] at hb

private lemma finish_round_preserves_canon
    {H : Type} (digest : aspis_core.digest.Digest32 H)
    (transcript transcript' : r1_wire.SemanticTranscript H)
    (output output' : alloc.vec.Vec U8)
    (point point' : Array aspis_core.field.QM31 10#usize)
    (running running' : aspis_core.field.QM31)
    (round : U32) (values : Array aspis_core.field.QM31 28#usize)
    (cpoint : ∀ c < 10, CanonQM31 point.val[c]!)
    (hfin : host_sumcheck.finish_round digest transcript output point running round values =
      ok (.Ok running', transcript', output', point')) :
    ∀ c < 10, CanonQM31 point'.val[c]! := by
  unfold host_sumcheck.finish_round at hfin
  obtain ⟨poly, _, hfin⟩ := I1.bind_returns _ _ _ hfin
  obtain ⟨q, _, hfin⟩ := I1.bind_returns _ _ _ hfin
  obtain ⟨b, _, hfin⟩ := I1.bind_returns _ _ _ hfin
  cases b with
  | true =>
    simp only [↓reduceIte, lift, bind_tc_eq, bind_ok, Result.ok.injEq, Prod.mk.injEq,
      reduceCtorEq, false_and] at hfin
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_tc_eq, bind_ok] at hfin
    obtain ⟨a, _, hfin⟩ := I1.bind_returns _ _ _ hfin
    obtain ⟨v, _, hfin⟩ := I1.bind_returns _ _ _ hfin
    obtain ⟨r, _, hfin⟩ := I1.bind_returns _ _ _ hfin
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hfin
    | Ok wire =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at hfin
      obtain ⟨psem, hsem, hfin⟩ := I1.bind_returns _ _ _ hfin
      rcases psem with ⟨r1, t1⟩
      cases r1 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hfin
      | Ok chal =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at hfin
        obtain ⟨point1, hupd, hfin⟩ := I1.bind_returns _ _ _ hfin
        obtain ⟨r2, _, hfin⟩ := I1.bind_returns _ _ _ hfin
        cases r2 with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hfin
        | Ok u =>
          cases u
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hfin
          obtain ⟨o1, _, hfin⟩ := I1.bind_returns _ _ _ hfin
          obtain ⟨q1, _, hfin⟩ := I1.bind_returns _ _ _ hfin
          obtain ⟨q2, _, hfin⟩ := I1.bind_returns _ _ _ hfin
          have he := Result.ok_injective hfin
          have hp : point1 = point' := congrArg (fun p => p.2.2.2) he
          subst hp
          have cchal : CanonQM31 chal := I3.semantic_ok_canon27 digest transcript _ _ chal t1 hsem
          exact array_update_canon point _ chal point1 cpoint cchal hupd

private lemma prove_folded_round_preserves
    {H F : Type} (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose0 : F)
    (hcap : ∀ claims pt out capOut, inst.call_mut compose0 (claims, pt) = ok (.Ok out, capOut) → capOut = compose0)
    (transcript transcript' : r1_wire.SemanticTranscript H)
    (output output' : alloc.vec.Vec U8)
    (tables tables' : host_sumcheck.Folded)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (point point' : Array aspis_core.field.QM31 10#usize)
    (running running' : aspis_core.field.QM31)
    (round : U32) (hr : round.val < 10) (compose' : F)
    (cpoint : ∀ c < 10, CanonQM31 point.val[c]!)
    (hpr : host_sumcheck.prove_folded_round digest inst transcript output tables columns point running round compose0 =
      ok (.Ok running', transcript', output', tables', point', compose')) :
    compose' = compose0 ∧ (∀ c < 10, CanonQM31 point'.val[c]!) := by
  unfold host_sumcheck.prove_folded_round at hpr
  obtain ⟨prv, hrv, hpr1⟩ := I1.bind_returns _ _ _ hpr
  rcases prv with ⟨r, point1, compose1⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hpr1
  | Ok vals =>
    obtain ⟨cf, hcf, hpr2⟩ := I1.bind_returns _ _ _ hpr1
    simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    subst hcf
    dsimp only at hpr2
    obtain ⟨pfin, hfin, hpr3⟩ := I1.bind_returns _ _ _ hpr2
    rcases pfin with ⟨r1, t1, o1, point2⟩
    cases r1 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hpr3
    | Ok v1 =>
      obtain ⟨cf1, hcf1, hpr4⟩ := I1.bind_returns _ _ _ hpr3
      simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      subst hcf1
      dsimp only at hpr4
      have h9u32 : (9#u32).val = 9 := rfl
      have hrem_val : (U32.wrapping_sub 9#u32 round).val = 9 - round.val :=
        u32_wrapping_sub_val 9#u32 round (by omega)
      have hrr : round.val + 1 + (U32.wrapping_sub 9#u32 round).val = 10 := by omega
      have hhalf : (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round)).val ≤ 512 := by
        have h1u : (1#usize).val = 1 := rfl
        have hpow_le : 2 ^ (U32.wrapping_sub 9#u32 round).val ≤ 512 :=
          Nat.pow_le_pow_right (by omega) (by omega : (U32.wrapping_sub 9#u32 round).val ≤ 9)
        have hshl := usize_wrapping_shl_val 1#usize (U32.wrapping_sub 9#u32 round) (by omega) (by rw [h1u]; omega)
        rw [h1u, Nat.one_mul] at hshl
        omega
      unfold host_sumcheck.folded_round_values at hrv
      obtain ⟨rem, hrem_eq, hrv⟩ := I1.bind_returns _ _ _ hrv
      obtain ⟨hlf, hhlf_eq, hrv⟩ := I1.bind_returns _ _ _ hrv
      obtain ⟨flips, _, hrv⟩ := I1.bind_returns _ _ _ hrv
      obtain ⟨flips1, _, hrv⟩ := I1.bind_returns _ _ _ hrv
      obtain ⟨fs, _, hrv⟩ := I1.bind_returns _ _ _ hrv
      have erem : rem = U32.wrapping_sub 9#u32 round := (by simpa [lift] using hrem_eq : U32.wrapping_sub 9#u32 round = rem).symm
      have ehlf : hlf = Usize.wrapping_shl 1#usize rem := (by simpa [lift] using hhlf_eq : Usize.wrapping_shl 1#usize rem = hlf).symm
      subst erem; subst ehlf
      obtain ⟨ec1, cpoint1⟩ := folded_round_values_loop_preserves inst compose0 hcap tables columns
        round (U32.wrapping_sub 9#u32 round) hrr (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round))
        flips1 hhalf fs 28 point
        (Array.repeat 28#usize aspis_core.field.QM31.ZERO) 0#u32 vals point1 compose1 (by simp) cpoint hrv
      subst ec1
      have cpoint2 := finish_round_preserves_canon digest transcript t1 output o1 point1 point2
        running v1 round vals cpoint1 hfin
      by_cases hr9 : round < 9#u32
      · simp only [if_pos hr9] at hpr4
        obtain ⟨idx, _, hpr5⟩ := I1.bind_returns _ _ _ hpr4
        obtain ⟨q, _, hpr6⟩ := I1.bind_returns _ _ _ hpr5
        obtain ⟨tab1, _, hpr7⟩ := I1.bind_returns _ _ _ hpr6
        have he := Result.ok_injective hpr7
        have hp : point2 = point' := congrArg (fun p => p.2.2.2.2.1) he
        have hc : compose1 = compose' := congrArg (fun p => p.2.2.2.2.2) he
        subst hp; subst hc
        exact ⟨rfl, cpoint2⟩
      · simp only [if_neg hr9] at hpr4
        have he := Result.ok_injective hpr4
        have hp : point2 = point' := congrArg (fun p => p.2.2.2.2.1) he
        have hc : compose1 = compose' := congrArg (fun p => p.2.2.2.2.2) he
        subst hp; subst hc
        exact ⟨rfl, cpoint2⟩

/-- Core folded sumcheck soundness from an `Ok` return:
    if `host_sumcheck.prove_sumcheck_folded` returns `Ok (pF, rF)`, then `pF` and `rF` are canonical
    and `absQM31 rF` equals `evalCompose` at the MLE point claims of `pF`. -/
theorem prove_sumcheck_folded_of_ok
    {H F : Type} (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (compose0 : F)
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (hcap : ∀ claims pt out capOut, inst.call_mut compose0 (claims, pt) = ok (.Ok out, capOut) → capOut = compose0)
    (hcompose : ∀ (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
        (pt : Array aspis_core.field.QM31 10#usize) (out : aspis_core.field.QM31) (capOut : F),
      (∀ k < 3, ∀ l < 29, CanonQM31 (claims.val[k]!).val[l]!) →
      (∀ j < 10, CanonQM31 pt.val[j]!) →
      inst.call_mut compose0 (claims, pt) = ok (.Ok out, capOut) →
      capOut = compose0 ∧ CanonQM31 out ∧
      absQM31 out = evalCompose
        (fun k l => absQM31 (claims.val[k.val]!).val[l.val]!)
        (fun j => absQM31 pt.val[j.val]!))
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hpc : PointClaimsSpec columns)
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31)
    (pF : Array aspis_core.field.QM31 10#usize) (rF : aspis_core.field.QM31)
    (tF : r1_wire.SemanticTranscript H) (oF : alloc.vec.Vec U8)
    (hok : host_sumcheck.prove_sumcheck_folded digest inst transcript output initial_claim columns compose0 =
      ok (.Ok (pF, rF), tF, oF)) :
    (∀ q ∈ pF.val, CanonQM31 q) ∧ CanonQM31 rF ∧
      absQM31 rF = evalCompose
        (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
          (stmtPoint (fun i => absQM31 pF.val[i]!) k))
        (fun j => absQM31 pF.val[j.val]!) := by
  unfold host_sumcheck.prove_sumcheck_folded at hok
  obtain ⟨b, _, hok⟩ := I1.bind_returns _ _ _ hok
  cases b with
  | false =>
    change ok (core.result.Result.Err r1_wire.Error.Public, transcript, output) = _ at hok
    have he := Result.ok_injective hok
    have h0 := congrArg Prod.fst he
    cases h0
  | true =>
    change (do
      let (r, transcript1, output1, _) ←
        host_sumcheck.prove_sumcheck_folded_full digest inst transcript output initial_claim columns compose0
      ok (r, transcript1, output1)) = ok (.Ok (pF, rF), tF, oF) at hok
    obtain ⟨pfull, hfull, hok⟩ := I1.bind_returns _ _ _ hok
    rcases pfull with ⟨res, t1, o1, c1⟩
    have he := Result.ok_injective hok
    have hres : res = .Ok (pF, rF) := congrArg Prod.fst he
    have ht1 : t1 = tF := congrArg (fun p => p.2.1) he
    have ho1 : o1 = oF := congrArg (fun p => p.2.2) he
    rw [hres, ht1, ho1] at hfull
    unfold host_sumcheck.prove_sumcheck_folded_full at hfull
    obtain ⟨tables0, _, hfull⟩ := I1.bind_returns _ _ _ hfull
    have hloop_aux : ∀ (n : Nat) (t : r1_wire.SemanticTranscript H) (o : alloc.vec.Vec U8)
        (tables : host_sumcheck.Folded) (point : Array aspis_core.field.QM31 10#usize)
        (running : aspis_core.field.QM31) (round : U32),
        10 - round.val = n →
        (∀ c < 10, CanonQM31 point.val[c]!) →
        host_sumcheck.prove_sumcheck_folded_full_loop digest inst t o columns compose0 tables point running round =
          ok (.Ok (pF, rF), tF, oF, c1) →
        (∀ c < 10, CanonQM31 pF.val[c]!) ∧ CanonQM31 rF ∧
          absQM31 rF = evalCompose
            (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
              (stmtPoint (fun i => absQM31 pF.val[i]!) k))
            (fun j => absQM31 pF.val[j.val]!) := by
      intro n
      induction n with
      | zero =>
        intro t o tables point running round hdiff cpoint hloop
        have hge : ¬ (round < 10#u32) := by intro hlt; have : round.val < 10 := hlt; omega
        unfold host_sumcheck.prove_sumcheck_folded_full_loop at hloop
        rcases loop_inv_ok _ _ _ hloop with ⟨x', hb, _⟩ | hb
        · unfold host_sumcheck.prove_sumcheck_folded_full_loop.body at hb
          simp only [if_neg hge] at hb
          obtain ⟨r, _, hb⟩ := I1.bind_returns _ _ _ hb
          cases r with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at hb
          | Ok claims =>
            simp [core.result.Result.Insts.CoreOpsTry.branch] at hb
            obtain ⟨pc1, _, hb⟩ := I1.bind_returns _ _ _ hb
            rcases pc1 with ⟨r1, comp1⟩
            cases r1 with
            | Err e =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at hb
            | Ok val1 =>
              simp [core.result.Result.Insts.CoreOpsTry.branch] at hb
              obtain ⟨bne, _, hb⟩ := I1.bind_returns _ _ _ hb
              cases bne with
              | true => simp only [↓reduceIte, Result.ok.injEq, reduceCtorEq] at hb
              | false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at hb
        · unfold host_sumcheck.prove_sumcheck_folded_full_loop.body at hb
          simp only [if_neg hge] at hb
          obtain ⟨claims, hpc_eq, cclaims, eclaims⟩ := hpc.point_claims_ok point cpoint
          rw [hpc_eq, bind_ok] at hb
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hb
          obtain ⟨pc1, hcall, hb⟩ := I1.bind_returns _ _ _ hb
          rcases pc1 with ⟨r1, comp1⟩
          cases r1 with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, Result.ok.injEq, ControlFlow.done.injEq, Prod.mk.injEq,
              reduceCtorEq, false_and] at hb
          | Ok val1 =>
            simp [core.result.Result.Insts.CoreOpsTry.branch] at hb
            obtain ⟨bne, hbne, hb⟩ := I1.bind_returns _ _ _ hb
            cases bne with
            | true =>
              simp only [↓reduceIte, Result.ok.injEq, ControlFlow.done.injEq, Prod.mk.injEq,
                reduceCtorEq, false_and] at hb
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, ControlFlow.done.injEq,
                Prod.mk.injEq, core.result.Result.Ok.injEq] at hb
              obtain ⟨⟨rfl, rfl⟩, _, _, _⟩ := hb
              have heq := qm31_eq_of_ne_false val1 running hbne
              subst heq
              obtain ⟨_, cval1, eval1⟩ := hcompose claims point val1 comp1 cclaims cpoint hcall
              refine ⟨cpoint, cval1, ?_⟩
              rw [eval1]
              refine congrArg (fun f => evalCompose f _) ?_
              funext k l
              exact eclaims k l.val l.isLt
      | succ k ih =>
        intro t o tables point running round hdiff cpoint hloop
        have hlt : round < 10#u32 := by change round.val < 10; omega
        unfold host_sumcheck.prove_sumcheck_folded_full_loop at hloop
        rcases loop_inv_ok _ _ _ hloop with ⟨x', hb, hrest⟩ | hb
        · unfold host_sumcheck.prove_sumcheck_folded_full_loop.body at hb
          simp only [if_pos hlt] at hb
          obtain ⟨ppr, hpr, hb⟩ := I1.bind_returns _ _ _ hb
          rcases ppr with ⟨r, t', o', tables', point', compose'⟩
          cases r with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at hb
          | Ok running' =>
            simp [core.result.Result.Insts.CoreOpsTry.branch] at hb
            obtain ⟨rnext, hrnext, hb⟩ := I1.bind_returns _ _ _ hb
            have ex := ControlFlow.cont.inj (Result.ok_injective hb)
            subst ex
            have ern : rnext = U32.wrapping_add round 1#u32 := (by simpa [lift] using hrnext : U32.wrapping_add round 1#u32 = rnext).symm
            subst ern
            obtain ⟨ec', cpoint'⟩ := prove_folded_round_preserves digest inst compose0 hcap
              t t' o o' tables tables' columns point point' running running' round (by omega)
              compose' cpoint hpr
            subst ec'
            have hr1 : (U32.wrapping_add round 1#u32).val = round.val + 1 := by
              have h1u : (1#u32).val = 1 := rfl
              exact u32_wrapping_add_val round 1#u32 (by omega)
            exact ih t' o' tables' point' running' (U32.wrapping_add round 1#u32) (by omega) cpoint' hrest
        · unfold host_sumcheck.prove_sumcheck_folded_full_loop.body at hb
          simp only [if_pos hlt] at hb
          obtain ⟨ppr, _, hb⟩ := I1.bind_returns _ _ _ hb
          rcases ppr with ⟨r, t', o', tables', point', compose'⟩
          cases r with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, Result.ok.injEq, ControlFlow.done.injEq, Prod.mk.injEq,
              reduceCtorEq, false_and] at hb
          | Ok running' =>
            simp [core.result.Result.Insts.CoreOpsTry.branch] at hb
            obtain ⟨rnext, _, hb⟩ := I1.bind_returns _ _ _ hb
            simp only [Result.ok.injEq, reduceCtorEq] at hb
    have czero : ∀ c < 10, CanonQM31 (Array.repeat 10#usize aspis_core.field.QM31.ZERO).val[c]! := by
      intro c hc
      have hrep : (Array.repeat 10#usize aspis_core.field.QM31.ZERO).val = List.replicate 10 aspis_core.field.QM31.ZERO := rfl
      rw [hrep, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos hc]
      exact qm31_zero_canon
    obtain ⟨cpF, crF, erF⟩ := hloop_aux 10 transcript output tables0
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO) initial_claim 0#u32 (by simp) czero hfull
    refine ⟨?_, crF, erF⟩
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hi10 : i < 10 := by
      have hp := pF.property
      have h10 : (10#usize).val = 10 := rfl
      omega
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi] using cpF i hi10

end FoldOkInternal

open I3 in
/-- Equality between `roundOracleTerm` at round 9 and `hostEvalCompose` at the MLE point claims. -/
theorem roundOracleTerm9_eval_eq_hostEvalCompose
    (sp : I3.DigestPublic) (columns : I3.QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (pF : Array aspis_core.field.QM31 10#usize) :
    (roundOracleTerm(sp, columns, c, eta, coefficients,
      (fun i => PVQM31.absQM31 pF[i]!), 9#u32)).eval (PVQM31.absQM31 pF[9]!) =
      hostEvalCompose sp c eta coefficients
        (fun k l => mle 10 (fun row => Pin3Fold.absQM31 (columns.val[l.val]!).val[row]!)
          (stmtPoint (fun i => Pin3Fold.absQM31 pF.val[i]!) k))
        (fun j => Pin3Fold.absQM31 pF.val[j.val]!) := by
  have hrem0 : (U32.wrapping_sub 9#u32 9#u32).val = 0 := by
    have h9 : (9#u32).val = 9 := rfl
    rw [u32_wrapping_sub_val 9#u32 9#u32 (by omega), h9]
  have hshl : (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 9#u32)).val = 1 := by
    have h1u : (1#usize).val = 1 := rfl
    have h := usize_wrapping_shl_val 1#usize (U32.wrapping_sub 9#u32 9#u32) (by rw [hrem0]; norm_num) (by rw [h1u, hrem0]; norm_num)
    rw [h1u, hrem0] at h; simpa using h
  rw [I3.sampleSumPolynomial_eval, hshl, Finset.sum_range_one]
  refine (actualOracleSum_eval_eq_hostEvalCompose sp columns c eta coefficients _ _).trans ?_
  have hpt : ∀ i, i < 10 →
      (I3.selectorLine (I3.suffixBase (fun i => PVQM31.absQM31 pF[i]!) 9#u32
        (U32.wrapping_sub 9#u32 9#u32) (I2.usizen9 0) (U32.wrapping_sub 9#u32 9#u32).val)
        (9#u32).val i).eval (PVQM31.absQM31 pF[9]!) = PVQM31.absQM31 pF.val[i]! := by
    intro i hi
    unfold I3.selectorLine
    by_cases h9 : i = 9
    · subst h9
      simp only [show (9#u32).val = 9 from rfl, ↓reduceIte, Polynomial.eval_X]
      exact congrArg PVQM31.absQM31 (Array.getElem!_Nat_eq pF 9)
    · simp only [show (9#u32).val = 9 from rfl, if_neg h9, Polynomial.eval_C]
      rw [hrem0]
      unfold I3.suffixBase
      exact congrArg PVQM31.absQM31 (Array.getElem!_Nat_eq pF i)
  have hpt' : ∀ i, i < 10 →
      ((I3.selectorLine (I3.suffixBase (fun i => PVQM31.absQM31 pF[i]!) 9#u32
        (U32.wrapping_sub 9#u32 9#u32) (I2.usizen9 0) (U32.wrapping_sub 9#u32 9#u32).val)
        (9#u32).val i).eval (PVQM31.absQM31 pF[9]!) : Pin3Fold.QM31Exact) = Pin3Fold.absQM31 pF.val[i]! :=
    fun i hi => hpt i hi
  let f1 : Nat → Pin3Fold.QM31Exact := fun i =>
    (I3.selectorLine (I3.suffixBase (fun i => PVQM31.absQM31 pF[i]!) 9#u32
      (U32.wrapping_sub 9#u32 9#u32) (I2.usizen9 0) (U32.wrapping_sub 9#u32 9#u32).val)
      (9#u32).val i).eval (PVQM31.absQM31 pF[9]!)
  let f2 : Nat → Pin3Fold.QM31Exact := fun i => Pin3Fold.absQM31 pF.val[i]!
  have hf : ∀ i, i < 10 → f1 i = f2 i := fun i hi => hpt' i hi
  have hcarry : ∀ d ≤ 10, succCarry 10 f1 d = succCarry 10 f2 d := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      unfold succCarry
      rw [hf (10 - 1 - d) (by omega), ih (by omega)]
  have hstmt : ∀ (k : Fin 3) (m : Nat), m < 10 → stmtPoint f1 k m = stmtPoint f2 k m := by
    intro k m hm10
    unfold stmtPoint
    fin_cases k
    · exact hf m hm10
    · unfold succPoint
      simp only [hm10, ↓reduceIte, hf m hm10, hcarry (10 - 1 - m) (by omega)]
    · unfold absorbedPoint
      by_cases h67 : m = 6 ∨ m = 7
      · simp only [h67, ↓reduceIte, hf m hm10]
      · simp only [h67, ↓reduceIte, hf m hm10]
  refine congrArg₂ (hostEvalCompose sp c eta coefficients) ?_ ?_
  · funext k l
    exact mle_congr _ (hstmt k)
  · funext j
    exact hf j.val j.isLt

#print axioms prove_sumcheck_folded_of_ok
#print axioms roundOracleTerm9_eval_eq_hostEvalCompose
end Pin3Redo
