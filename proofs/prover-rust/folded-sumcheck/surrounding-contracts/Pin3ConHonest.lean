import Pin3ConTranscriptTotal
import Pin3RedoHonest

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Con
open Aeneas Aeneas.Std Result ProverAspis Pin3Fold Pin3Redo Polynomial

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

/-- Named model event outside which round 9 of `host_sumcheck.finish_round` avoids
    `r1_wire.Error.ActivePole`: all three round-9 pole/rank guards hold on the 10-coordinate
    sumcheck challenge vector `alpha`. -/
def NoActivePole (alpha : Array aspis_core.field.QM31 10#usize) : Prop :=
  prover.extra_mask_full_rank alpha.val[8]! alpha.val[9]! = ok true ∧
  prover.trace_guard_early16 alpha = ok true ∧
  prover.guard3.round_guard3 alpha = ok true

theorem check_extra_mask_challenges_ok_of_noActivePole
    (round : U32) (point : Array aspis_core.field.QM31 10#usize)
    (h : round = 9#u32 → NoActivePole point) :
    prover.check_extra_mask_challenges round point = ok (.Ok ()) := by
  unfold prover.check_extra_mask_challenges
  by_cases h9 : round = 9#u32
  · simp only [h9, ↓reduceIte]
    obtain ⟨hrank, hearly, hguard3⟩ := h h9
    have h8 : Array.index_usize point 8#usize = ok point.val[8]! := by
      have hl : 8 < point.val.length := by have hp := point.property; change point.val.length = 10 at hp; omega
      simp [Array.index_usize, List.getElem?_eq_getElem hl, List.getElem!_eq_getElem?_getD]
    have h9i : Array.index_usize point 9#usize = ok point.val[9]! := by
      have hl : 9 < point.val.length := by have hp := point.property; change point.val.length = 10 at hp; omega
      simp [Array.index_usize, List.getElem?_eq_getElem hl, List.getElem!_eq_getElem?_getD]
    simp only [h8, h9i, hrank, hearly, hguard3, ↓reduceIte, bind_tc_eq, bind_ok]
  · simp only [h9, ↓reduceIte]

private lemma exists_canon_m31 (x : M31Exact) : ∃ m : aspis_core.field.M31, CanonM31 m ∧ absM31 m = x := by
  have hx : x.val < M31P := x.val_lt
  have hlt : x.val < 2 ^ 32 := by unfold M31P at hx; omega
  refine ⟨UScalar.ofNatCore x.val hlt, hx, ?_⟩
  unfold absM31
  change ((x.val : Nat) : ZMod M31P) = x
  exact ZMod.natCast_zmod_val x

private lemma exists_canon_cm31 (x : CM31Exact) : ∃ c : aspis_core.field.CM31, CanonCM31 c ∧ absCM31 c = x := by
  obtain ⟨a, ca, ea⟩ := exists_canon_m31 x.1
  obtain ⟨b, cb, eb⟩ := exists_canon_m31 x.2
  refine ⟨{ a := a, b := b }, ⟨ca, cb⟩, ?_⟩
  cases x
  simp only [absCM31, ea, eb]

theorem exists_canon_qm31 (x : QM31Exact) : ∃ q : aspis_core.field.QM31, CanonQM31 q ∧ absQM31 q = x := by
  obtain ⟨c0, cc0, ec0⟩ := exists_canon_cm31 x.1
  obtain ⟨c1, cc1, ec1⟩ := exists_canon_cm31 x.2
  refine ⟨{ c0 := c0, c1 := c1 }, ⟨cc0, cc1⟩, ?_⟩
  cases x
  simp only [absQM31, ec0, ec1]

private lemma exists_canon_eval_array (P : Polynomial QM31Exact) :
    ∃ vals : Array aspis_core.field.QM31 28#usize,
      (∀ j < 28, CanonQM31 vals.val[j]!) ∧
      (∀ j : Nat, j < 28 → absQM31 vals.val[j]! = P.eval (j : QM31Exact)) := by
  have hex : ∀ j : Fin 28, ∃ q : aspis_core.field.QM31, CanonQM31 q ∧ absQM31 q = P.eval (j.val : QM31Exact) :=
    fun j => exists_canon_qm31 (P.eval (j.val : QM31Exact))
  choose f hf_c hf_e using hex
  let l : List aspis_core.field.QM31 := List.ofFn f
  have hl : l.length = 28 := List.length_ofFn
  refine ⟨Array.make 28#usize l (by simpa using hl), ?_, ?_⟩
  · intro j hj
    have hjl : j < l.length := by omega
    have hval : (Array.make 28#usize l (by simpa using hl)).val = l := by simp
    rw [hval, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
    change CanonQM31 (List.ofFn f)[j]
    rw [List.getElem_ofFn]
    exact hf_c ⟨j, hj⟩
  · intro j hj
    have hjl : j < l.length := by omega
    have hval : (Array.make 28#usize l (by simpa using hl)).val = l := by simp
    rw [hval, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
    change absQM31 (List.ofFn f)[j] = P.eval (j : QM31Exact)
    rw [List.getElem_ofFn]
    exact hf_e ⟨j, hj⟩

/-- Honest transcript evolution predicate: tracks the deterministic 10-round sumcheck challenge
    vector `finalPoint` produced by drawing each round's challenge from the honest round polynomial
    record, independent of `finish_round` and `check_extra_mask_challenges`. -/
def HonestTranscriptPoint {H : Type}
    (digest : aspis_core.digest.Digest32 H)
    (roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact) :
    Nat → U32 → r1_wire.SemanticTranscript H →
      Array aspis_core.field.QM31 10#usize → (Nat → QM31Exact) →
      Array aspis_core.field.QM31 10#usize → Prop
  | 0, _, _, point, _, finalPoint => finalPoint = point
  | n + 1, round, transcript, point, cs, finalPoint =>
      ∃ values coeffs wv enc wire chal transcript' point',
        (∀ j < 28, CanonQM31 values.val[j]!) ∧
        (∀ j : Nat, j < 28 → absQM31 values.val[j]! = (roundPoly cs round.val).eval (j : QM31Exact)) ∧
        host_sumcheck.interpolate values = ok coeffs ∧
        host_sumcheck.wide_values coeffs = ok wv ∧
        r1_wire.encode_value_slice (Array.to_slice wv) = ok enc ∧
        r1_wire.record (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) (alloc.vec.Vec.deref enc) = ok (.Ok wire) ∧
        r1_wire.SemanticTranscript.semantic digest transcript
          (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) (alloc.vec.Vec.deref wire) = ok (.Ok chal, transcript') ∧
        Array.update point (UScalar.cast .Usize round) chal = ok point' ∧
        HonestTranscriptPoint digest roundPoly n (U32.wrapping_add round 1#u32)
          transcript' point' (Function.update cs round.val (absQM31 chal)) finalPoint

private lemma u32_cast_usize_val_con (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hx : x.val < 2 ^ 32 := x.bv.isLt
  have hsz := usize_size_ge
  rw [UScalar.size_def] at hsz
  exact Nat.mod_eq_of_lt (by omega)

private lemma row_next_succ (round : U32) (hr : round.val < 9) :
    U8.wrapping_add (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) 1#u8 =
      U8.wrapping_add 15#u8 (UScalar.cast .U8 (U32.wrapping_add round 1#u32)) := by
  apply UScalar.eq_of_val_eq
  have hr1 : (U32.wrapping_add round 1#u32).val = round.val + 1 :=
    u32_wrapping_add_val round 1#u32 (by change round.val + 1 < 4294967296; omega)
  have hc1 : (UScalar.cast .U8 round).val = round.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change round.val < 256; omega)
  have hc2 : (UScalar.cast .U8 (U32.wrapping_add round 1#u32)).val = round.val + 1 := by
    rw [UScalar.cast_val_eq, hr1]; exact Nat.mod_eq_of_lt (by change round.val + 1 < 256; omega)
  have h15 : (15#u8).val = 15 := rfl
  have h1 : (1#u8).val = 1 := rfl
  rw [U8.wrapping_add_val_eq, U8.wrapping_add_val_eq, U8.wrapping_add_val_eq,
    hc1, hc2, h15, h1, UScalar.size_def]
  have h256 : 2 ^ UScalarTy.U8.numBits = 256 := rfl
  rw [h256]
  omega

private lemma qm31_ne_canon_false_con (a b : aspis_core.field.QM31)
    (ca : CanonQM31 a) (cb : CanonQM31 b) (heq : absQM31 a = absQM31 b) :
    core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 a b = ok false := by
  unfold core.cmp.PartialEq.ne.trait_default
  change (do let b ← aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq a b; ok !b) = ok false
  rw [qm31_eq_canon_spec a b ca cb, decide_eq_true heq]
  simp only [bind_ok, Bool.not_true]

/-- Inductive discharge of `Pin3Redo.FinishRoundTrace` across the remaining `n` rounds,
    requiring `NoActivePole` only on the final 10-coordinate point reached by the honest transcript. -/
theorem finish_round_trace_of_noActivePole_aux
    {H : Type} (digest : aspis_core.digest.Digest32 H)
    (hdigest_total : ∀ (h : H) (s : Slice (Slice U8)), ∃ out, digest.digest h s = ok out)
    (hpoly : PolyOpsSpec)
    (roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact)
    (hdeg : ∀ cs r, r < 10 → (roundPoly cs r).natDegree < 28) :
    ∀ (n : Nat) (round : U32) (transcript : r1_wire.SemanticTranscript H)
      (output : alloc.vec.Vec U8) (point : Array aspis_core.field.QM31 10#usize)
      (cs : Nat → QM31Exact),
      round.val + n = 10 →
      (n > 0 → transcript.next_row = U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) →
      output.val.length + 901 * n ≤ Usize.max →
      (∀ finalPoint, HonestTranscriptPoint digest roundPoly n round transcript point cs finalPoint →
        NoActivePole finalPoint) →
      FinishRoundTrace digest roundPoly n round transcript output point cs := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ _ _
    trivial
  | succ m ih =>
    intro round transcript output point cs hn hnext hfit hno_pole
    have hr : round.val < 10 := by omega
    have hnext' : transcript.next_row = U8.wrapping_add 15#u8 (UScalar.cast .U8 round) := hnext (by omega)
    obtain ⟨values, cvals, evals⟩ := exists_canon_eval_array (roundPoly cs round.val)
    obtain ⟨coeffs, boundary, hinterp, ccoeffs, hbdry, cbdry, ebdry, heval_poly⟩ :=
      hpoly.interp_boundary_eval values (roundPoly cs round.val) (hdeg cs round.val hr) cvals evals
    obtain ⟨running, crun, erun⟩ := exists_canon_qm31
      ((roundPoly cs round.val).eval 0 + (roundPoly cs round.val).eval 1)
    have hne : core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31
        boundary running = ok false :=
      qm31_ne_canon_false_con boundary running cbdry crun (ebdry.trans erun.symm)
    obtain ⟨wv, enc, wire, hwv, henc, hrec, hwire_len, hparse⟩ :=
      encode_and_record_total_round round hr coeffs ccoeffs
    obtain ⟨chal, transcript', hsem, cchal, hnext_out⟩ :=
      semantic_total_round digest hdigest_total transcript round hr hnext'
        (alloc.vec.Vec.deref wire) (alloc.vec.Vec.deref enc) hparse
    have hrc : (UScalar.cast .Usize round).val = round.val := u32_cast_usize_val_con round
    have hplen : round.val < point.val.length := by have h := point.property; change point.val.length = 10 at h; omega
    have hupd : ∃ point', Array.update point (UScalar.cast .Usize round) chal = ok point' ∧
        point'.val = point.val.set round.val chal := by
      have hupd_gen : ∀ (idx : Usize), idx.val = round.val →
          ∃ point', Array.update point idx chal = ok point' ∧ point'.val = point.val.set round.val chal := by
        intro idx hidx
        have hlt10 : idx.val < 10 := by omega
        simp [Array.update, hlt10]
        rw [hidx]
      exact hupd_gen (UScalar.cast .Usize round) hrc
    obtain ⟨point', hpt', hpt'_val⟩ := hupd
    have hpt'_at : point'.val[round.val]! = chal := by
      rw [hpt'_val]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hplen]
    have hpt'_idx : Array.index_usize point' (UScalar.cast .Usize round) = ok chal := by
      have hidx_gen : ∀ (idx : Usize), idx.val = round.val → Array.index_usize point' idx = ok chal := by
        intro idx hidx
        have h1 : point'.val[idx.val]? = some chal := by
          rw [hidx, hpt'_val, List.getElem?_set_self hplen]
        simp [Array.index_usize, h1]
      exact hidx_gen (UScalar.cast .Usize round) hrc
    have hmask : prover.check_extra_mask_challenges round point' = ok (.Ok ()) := by
      apply check_extra_mask_challenges_ok_of_noActivePole
      intro h9
      have hm0 : m = 0 := by
        have h9v : round.val = 9 := congrArg UScalar.val h9
        omega
      subst hm0
      exact hno_pole point' ⟨values, coeffs, wv, enc, wire, chal, transcript', point',
        cvals, evals, hinterp, hwv, henc, hrec, hsem, hpt', rfl⟩
    have hfit_step : output.val.length + (alloc.vec.Vec.deref wire).val.length ≤ Usize.max := by
      have hw : (alloc.vec.Vec.deref wire).val.length = 901 := by simpa [alloc.vec.Vec.deref] using hwire_len
      omega
    obtain ⟨output', hext, hout'_val⟩ := vec_extend_u8_total output (alloc.vec.Vec.deref wire) hfit_step
    obtain ⟨runningOut, heval_out, _, _⟩ := heval_poly chal cchal
    have hfin : host_sumcheck.finish_round digest transcript output point running round values =
        ok (.Ok runningOut, transcript', output', point') := by
      unfold host_sumcheck.finish_round
      simp [hinterp, hbdry, hne, lift, hwv, henc, hrec,
        core.result.Result.Insts.CoreOpsTry.branch, hsem, hpt', hpt'_idx, hmask, hext, heval_out]
    have hr1 : (U32.wrapping_add round 1#u32).val = round.val + 1 :=
      u32_wrapping_add_val round 1#u32 (by change round.val + 1 < 4294967296; omega)
    have hnext_rec : m > 0 → transcript'.next_row =
        U8.wrapping_add 15#u8 (UScalar.cast .U8 (U32.wrapping_add round 1#u32)) := by
      intro hm
      rw [hnext_out, hnext']
      exact row_next_succ round (by omega)
    have hfit_rec : output'.val.length + 901 * m ≤ Usize.max := by
      have hw : (alloc.vec.Vec.deref wire).val.length = 901 := by simpa [alloc.vec.Vec.deref] using hwire_len
      have hl : output'.val.length = output.val.length + 901 := by rw [hout'_val, List.length_append, hw]
      omega
    have hno_pole_rec : ∀ finalPoint,
        HonestTranscriptPoint digest roundPoly m (U32.wrapping_add round 1#u32)
          transcript' point' (Function.update cs round.val (absQM31 chal)) finalPoint →
        NoActivePole finalPoint := by
      intro fp hfp
      exact hno_pole fp ⟨values, coeffs, wv, enc, wire, chal, transcript', point',
        cvals, evals, hinterp, hwv, henc, hrec, hsem, hpt', hfp⟩
    have hrest := ih (U32.wrapping_add round 1#u32) transcript' output' point'
      (Function.update cs round.val (absQM31 chal)) (by omega) hnext_rec hfit_rec hno_pole_rec
    refine ⟨values, running, runningOut, transcript', output', point', cvals, evals, hfin, ?_⟩
    simpa only [hpt'_at] using hrest

/-- Full 10-round discharge of `Pin3Redo.FinishRoundTrace` outside the round-9 `ActivePole` event. -/
theorem finish_round_trace_honest
    {H : Type} (digest : aspis_core.digest.Digest32 H)
    (hdigest_total : ∀ (h : H) (s : Slice (Slice U8)), ∃ out, digest.digest h s = ok out)
    (hpoly : PolyOpsSpec)
    (roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact)
    (hdeg : ∀ cs r, r < 10 → (roundPoly cs r).natDegree < 28)
    (transcript : r1_wire.SemanticTranscript H)
    (hnext : transcript.next_row = 15#u8)
    (output : alloc.vec.Vec U8)
    (hfit : output.val.length + 9010 ≤ Usize.max)
    (hno_pole : ∀ finalPoint,
      HonestTranscriptPoint digest roundPoly 10 0#u32 transcript
        (Array.repeat 10#usize aspis_core.field.QM31.ZERO) (fun _ => 0) finalPoint →
      NoActivePole finalPoint) :
    FinishRoundTrace digest roundPoly 10 0#u32 transcript output
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO) (fun _ => 0) :=
  finish_round_trace_of_noActivePole_aux digest hdigest_total hpoly roundPoly hdeg
    10 0#u32 transcript output (Array.repeat 10#usize aspis_core.field.QM31.ZERO) (fun _ => 0)
    (by decide) (fun _ => by rw [hnext]; apply UScalar.eq_of_val_eq; rfl) (by omega) hno_pole

/-- Full 10-round discharge of `Pin3Fold.FoldedSumcheckHonest` outside the round-9 `ActivePole`
    event (uses `I3.qm31_sample_canon27` for canonical transcript challenge extraction). -/
theorem folded_sumcheck_honest_discharged
    {H : Type} (digest : aspis_core.digest.Digest32 H)
    (hdigest_total : ∀ (h : H) (s : Slice (Slice U8)), ∃ out, digest.digest h s = ok out)
    (hpoly : PolyOpsSpec)
    (roundPoly : (Nat → QM31Exact) → Nat → Polynomial QM31Exact)
    (hdeg : ∀ cs r, r < 10 → (roundPoly cs r).natDegree < 28)
    (transcript : r1_wire.SemanticTranscript H)
    (hnext : transcript.next_row = 15#u8)
    (output : alloc.vec.Vec U8)
    (hfit : output.val.length + 9010 ≤ Usize.max)
    (hno_pole : ∀ finalPoint,
      HonestTranscriptPoint digest roundPoly 10 0#u32 transcript
        (Array.repeat 10#usize aspis_core.field.QM31.ZERO) (fun _ => 0) finalPoint →
      NoActivePole finalPoint) :
    FoldedSumcheckHonest digest roundPoly 10 0#u32 transcript output
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO) (fun _ => 0) := by
  apply Pin3Redo.folded_sumcheck_honest_of_trace digest roundPoly
  · intro t t' tag wire chal hsem
    unfold r1_wire.SemanticTranscript.semantic at hsem
    split at hsem
    · simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hsem
    · obtain ⟨⟨r, t1⟩, _, hsem⟩ := I1.bind_returns _ _ _ hsem
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at hsem
      | Ok blk =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at hsem
        obtain ⟨q, hq, hsem⟩ := I1.bind_returns _ _ _ hsem
        have he := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hsem))
        subst he
        exact I3.qm31_sample_canon27 blk q hq
  · decide
  · exact finish_round_trace_honest digest hdigest_total hpoly roundPoly hdeg
      transcript hnext output hfit hno_pole

#print axioms check_extra_mask_challenges_ok_of_noActivePole
#print axioms exists_canon_qm31
#print axioms finish_round_trace_honest
#print axioms folded_sumcheck_honest_discharged
end Pin3Con
