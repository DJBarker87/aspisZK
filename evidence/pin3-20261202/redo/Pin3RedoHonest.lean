import Pin3FoldProveFull
import I3HostOracleCalls

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Redo
open Aeneas Aeneas.Std Result ProverAspis Pin3Fold Polynomial

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private lemma u32_to_usize_val (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hx := x.bv.isLt
  have hsz := usize_size_ge
  rw [UScalar.size_def] at hsz
  change x.val < 2 ^ 32 at hx
  exact Nat.mod_eq_of_lt (by omega)

private lemma listN_ext {α : Type} : ∀ {m : Nat} {a b : Data.ListN.ListN α m}, a.toList = b.toList → a = b
  | 0, .nil, .nil, _ => rfl
  | _ + 1, .cons _ _, .cons _ _, h => by
      simp only [Data.ListN.ListN.toList] at h
      injection h with h1 h2
      subst h1
      exact congrArg _ (listN_ext h2)

private lemma array_eq_of_getElem!_eq {α : Type} [Inhabited α] {n : Usize}
    (a b : Array α n) (h : ∀ i < n.val, a.val[i]! = b.val[i]!) : a = b := by
  have hval : a.val = b.val := by
    apply List.ext_getElem
    · rw [a.property, b.property]
    · intro i ha hb
      have hi : i < n.val := by rw [← a.property]; exact ha
      have hget := h i hi
      simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ha,
        List.getElem?_eq_getElem hb] using hget
  cases a; cases b
  exact congrArg (fun l => ({ list := l } : Array α n)) (listN_ext hval)

private lemma check_extra_mask_congr (round : U32) (hr : round.val < 10)
    (point pointMid : Array aspis_core.field.QM31 10#usize)
    (hpref : ∀ c < round.val, pointMid.val[c]! = point.val[c]!)
    (challenge : aspis_core.field.QM31)
    (ptActual ptMid : Array aspis_core.field.QM31 10#usize)
    (h1 : Array.update point (UScalar.cast .Usize round) challenge = ok ptActual)
    (h2 : Array.update pointMid (UScalar.cast .Usize round) challenge = ok ptMid)
    (hok : prover.check_extra_mask_challenges round ptActual = ok (.Ok ())) :
    prover.check_extra_mask_challenges round ptMid = ok (.Ok ()) := by
  by_cases h9 : round = 9#u32
  · subst h9
    have hrc : (UScalar.cast .Usize 9#u32).val = 9 := u32_to_usize_val 9#u32
    have hlen1 : 9 < point.val.length := by have hl : point.val.length = 10 := point.property; omega
    have hlen2 : 9 < pointMid.val.length := by have hl : pointMid.val.length = 10 := pointMid.property; omega
    have hv1 : ptActual.val = point.val.set 9 challenge := by
      simp [Array.update, hrc, List.getElem?_eq_getElem hlen1] at h1
      subst h1; simp
    have hv2 : ptMid.val = pointMid.val.set 9 challenge := by
      simp [Array.update, hrc, List.getElem?_eq_getElem hlen2] at h2
      subst h2; simp
    have heq : ptMid = ptActual := by
      apply array_eq_of_getElem!_eq
      intro i hi
      have hi10 : i < 10 := hi
      rw [hv1, hv2]
      by_cases hi9 : i = 9
      · subst hi9
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hlen1, List.getElem?_set_self hlen2]
      · have hilt9 : i < 9 := by omega
        have hi1 : i < point.val.length := by have hl : point.val.length = 10 := point.property; omega
        have hi2 : i < pointMid.val.length := by have hl : pointMid.val.length = 10 := pointMid.property; omega
        have hp := hpref i hilt9
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
          List.getElem?_eq_getElem hi2, Option.getD_some] at hp
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi9),
          List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, hp]
    rw [heq]; exact hok
  · unfold prover.check_extra_mask_challenges
    simp only [h9, ↓reduceIte]

/-- Inverting a successful `host_sumcheck.finish_round` call yields `FinishRoundHonest` for any
    prefix-agreeing `pointMid` and canonically-identical `values`. -/
theorem finish_round_honest_of_ok
    {H : Type} (digest : aspis_core.digest.Digest32 H)
    (transcript transcriptOut : r1_wire.SemanticTranscript H)
    (output outputOut : alloc.vec.Vec U8)
    (point pointOut : Array aspis_core.field.QM31 10#usize)
    (running runningOut : aspis_core.field.QM31)
    (round : U32) (hr : round.val < 10)
    (values : Array aspis_core.field.QM31 28#usize)
    (cvals : ∀ j < 28, Pin3Fold.CanonQM31 values.val[j]!)
    (hsem_canon : ∀ (tag : U8) (wire : Slice U8) (chal : aspis_core.field.QM31) (t' : r1_wire.SemanticTranscript H),
      r1_wire.SemanticTranscript.semantic digest transcript tag wire = ok (.Ok chal, t') →
      Pin3Fold.CanonQM31 chal)
    (hfin : host_sumcheck.finish_round digest transcript output point running round values =
      ok (.Ok runningOut, transcriptOut, outputOut, pointOut)) :
    ∃ challenge,
      Pin3Fold.CanonQM31 challenge ∧
      pointOut.val[round.val]! = challenge ∧
      (∀ c < round.val, pointOut.val[c]! = point.val[c]!) ∧
      ∀ vals pointMid coeffs,
        (∀ j < 28, Pin3Fold.CanonQM31 vals.val[j]!) →
        (∀ j < 28, Pin3Fold.absQM31 vals.val[j]! = Pin3Fold.absQM31 values.val[j]!) →
        (∀ c < round.val, pointMid.val[c]! = point.val[c]!) →
        host_sumcheck.interpolate vals = ok coeffs →
        FinishRoundHonest digest transcript output pointMid round coeffs transcriptOut outputOut challenge := by
  unfold host_sumcheck.finish_round at hfin
  obtain ⟨poly, hpoly, hfin⟩ := I1.bind_returns _ _ _ hfin
  obtain ⟨q, hq, hfin⟩ := I1.bind_returns _ _ _ hfin
  obtain ⟨b, hb, hfin⟩ := I1.bind_returns _ _ _ hfin
  cases b with
  | true =>
    simp only [↓reduceIte, lift, bind_tc_eq, bind_ok, Result.ok.injEq, Prod.mk.injEq,
      reduceCtorEq, false_and] at hfin
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_tc_eq, bind_ok] at hfin
    obtain ⟨wv, hwv, hfin⟩ := I1.bind_returns _ _ _ hfin
    obtain ⟨enc, henc, hfin⟩ := I1.bind_returns _ _ _ hfin
    obtain ⟨r, hrec, hfin⟩ := I1.bind_returns _ _ _ hfin
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hfin
    | Ok wire =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok] at hfin
      obtain ⟨p_sem, hsem, hfin⟩ := I1.bind_returns _ _ _ hfin
      rcases p_sem with ⟨r1, t1⟩
      cases r1 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at hfin
      | Ok chal =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at hfin
        obtain ⟨pt1, hpt1, hfin⟩ := I1.bind_returns _ _ _ hfin
        obtain ⟨r2, hmask, hfin⟩ := I1.bind_returns _ _ _ hfin
        cases r2 with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hfin
        | Ok u =>
          cases u
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok] at hfin
          obtain ⟨out1, hext, hfin⟩ := I1.bind_returns _ _ _ hfin
          obtain ⟨q1, hq1, hfin⟩ := I1.bind_returns _ _ _ hfin
          obtain ⟨q2, hq2, hfin⟩ := I1.bind_returns _ _ _ hfin
          have he := Result.ok_injective hfin
          have ht : t1 = transcriptOut := congrArg (fun p => p.2.1) he
          have ho : out1 = outputOut := congrArg (fun p => p.2.2.1) he
          have hp : pt1 = pointOut := congrArg (fun p => p.2.2.2) he
          subst t1 out1 pt1
          have cchal : Pin3Fold.CanonQM31 chal := hsem_canon _ _ chal transcriptOut hsem
          have hrc : (UScalar.cast .Usize round).val = round.val := u32_to_usize_val round
          have hplen : round.val < point.val.length := by have hl : point.val.length = 10 := point.property; omega
          have hpt_val : pointOut.val = point.val.set round.val chal := by
            simp [Array.update, hrc, List.getElem?_eq_getElem hplen] at hpt1
            subst hpt1; simp
          refine ⟨chal, cchal, ?_, ?_, ?_⟩
          · rw [hpt_val]
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hplen]
          · intro c hc
            have hcl : c < point.val.length := by have hl : point.val.length = 10 := point.property; omega
            rw [hpt_val]
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega : round.val ≠ c),
              List.getElem?_eq_getElem hcl]
          · intro vals pointMid coeffs cvals' evals' hpref hinterp
            have hvals_eq : vals = values := by
              apply array_eq_of_getElem!_eq
              intro j hj
              exact qm31_decode_injective _ _ (cvals' j hj) (cvals j hj) (evals' j hj)
            subst hvals_eq
            have hcoeffs_eq : coeffs = poly := Result.ok_injective (hinterp.symm.trans hpoly)
            subst hcoeffs_eq
            refine ⟨wv, enc, wire, hwv, henc, hrec, hsem, cchal, ?_, hext⟩
            intro ptMid hupdMid
            exact check_extra_mask_congr round hr point pointMid hpref chal pointOut ptMid hpt1 hupdMid hmask

/-- Per-round execution trace of `finish_round` calls across `n` rounds. -/
def FinishRoundTrace {H : Type}
    (digest : aspis_core.digest.Digest32 H)
    (roundPoly : (Nat → Pin3Fold.QM31Exact) → Nat → Polynomial Pin3Fold.QM31Exact) :
    Nat → U32 → r1_wire.SemanticTranscript H → alloc.vec.Vec U8 →
      Array aspis_core.field.QM31 10#usize → (Nat → Pin3Fold.QM31Exact) → Prop
  | 0, _, _, _, _, _ => True
  | n + 1, round, transcript, output, point, cs =>
      ∃ values running runningOut transcript' output' point',
        (∀ j : Nat, j < 28 → Pin3Fold.CanonQM31 values.val[j]!) ∧
        (∀ j : Nat, j < 28 → Pin3Fold.absQM31 values.val[j]! = (roundPoly cs round.val).eval (j : Pin3Fold.QM31Exact)) ∧
        host_sumcheck.finish_round digest transcript output point running round values =
          ok (.Ok runningOut, transcript', output', point') ∧
        FinishRoundTrace digest roundPoly n (U32.wrapping_add round 1#u32)
          transcript' output' point' (Function.update cs round.val (Pin3Fold.absQM31 point'.val[round.val]!))

/-- Discharge of `Pin3Fold.FoldedSumcheckHonest` from a single successful per-round `finish_round`
    execution trace and canonical transcript challenge extraction. -/
theorem folded_sumcheck_honest_of_trace
    {H : Type} (digest : aspis_core.digest.Digest32 H)
    (roundPoly : (Nat → Pin3Fold.QM31Exact) → Nat → Polynomial Pin3Fold.QM31Exact)
    (hsem_canon : ∀ (t t' : r1_wire.SemanticTranscript H) (tag : U8) (wire : Slice U8) (chal : aspis_core.field.QM31),
      r1_wire.SemanticTranscript.semantic digest t tag wire = ok (.Ok chal, t') →
      Pin3Fold.CanonQM31 chal) :
    ∀ (n : Nat) (round : U32) (transcript : r1_wire.SemanticTranscript H)
      (output : alloc.vec.Vec U8) (point : Array aspis_core.field.QM31 10#usize)
      (cs : Nat → Pin3Fold.QM31Exact),
      round.val + n = 10 →
      FinishRoundTrace digest roundPoly n round transcript output point cs →
      FoldedSumcheckHonest digest roundPoly n round transcript output point cs := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _
    trivial
  | succ m ih =>
    intro round transcript output point cs hn htr
    obtain ⟨values, running, runningOut, transcript', output', point', cvals, evals, hfin, hrest⟩ := htr
    have hr : round.val < 10 := by omega
    obtain ⟨chal, cchal, hpt_r, hpt_pref, hhon_step⟩ :=
      finish_round_honest_of_ok digest transcript transcript' output output' point point'
        running runningOut round hr values cvals (fun tag wire c t' h => hsem_canon transcript t' tag wire c h) hfin
    refine ⟨transcript', output', chal, ?_, ?_⟩
    · intro vals pointMid coeffs cvals' evals' _ hpref hinterp
      exact hhon_step vals pointMid coeffs cvals' (fun j hj => (evals' j hj).trans (evals j hj).symm) hpref hinterp
    · intro point'' cpoint'' hpref'' hpt''
      have hround1 : (U32.wrapping_add round 1#u32).val = round.val + 1 :=
        u32_wrapping_add_val round 1#u32 (by change round.val + 1 < 4294967296; omega)
      have hrest' : FinishRoundTrace digest roundPoly m (U32.wrapping_add round 1#u32)
          transcript' output' point' (Function.update cs round.val (Pin3Fold.absQM31 chal)) := by
        simpa only [hpt_r] using hrest
      have hhon_next := ih (U32.wrapping_add round 1#u32) transcript' output' point'
        (Function.update cs round.val (Pin3Fold.absQM31 chal)) (by omega) hrest'
      -- FoldedSumcheckHonest only depends on the prefix `c < round.val + 1` of `point'`,
      -- which agrees between `point''` and `point'`!
      have hpref_eq : ∀ c < (U32.wrapping_add round 1#u32).val, point''.val[c]! = point'.val[c]! := by
        intro c hc
        rw [hround1] at hc
        by_cases hcr : c < round.val
        · rw [hpref'' c hcr, hpt_pref c hcr]
        · have hce : c = round.val := by omega
          subst hce; rw [hpt'', hpt_r]
      -- Transport `FoldedSumcheckHonest` along prefix-equal points.
      clear ih hrest hrest' hfin hhon_step
      induction m generalizing round transcript' output' point' point'' cs with
      | zero => trivial
      | succ k _ =>
        obtain ⟨t2, o2, c2, h1, h2⟩ := hhon_next
        refine ⟨t2, o2, c2, ?_, ?_⟩
        · intro vals pMid coeffs cv ev cp hp hi
          exact h1 vals pMid coeffs cv ev cp (fun c hc => (hp c hc).trans (hpref_eq c hc)) hi
        · intro pNext cpNext hpNext hpAt
          exact h2 pNext cpNext (fun c hc => (hpNext c hc).trans (hpref_eq c hc)) hpAt

#print axioms finish_round_honest_of_ok
#print axioms folded_sumcheck_honest_of_trace
end Pin3Redo
