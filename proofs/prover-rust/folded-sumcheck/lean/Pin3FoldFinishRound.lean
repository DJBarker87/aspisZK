import Pin3FoldBase
import Pin3FoldPoly

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

private theorem u32_cast_usize_val (x : U32) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq, ← UScalar.size_def]
  have hs := usize_size_ge
  have hx : x.val < 4294967296 := x.hBounds
  exact Nat.mod_eq_of_lt (by omega)

private theorem qm31_ne_canon_false (a b : aspis_core.field.QM31)
    (ca : CanonQM31 a) (cb : CanonQM31 b) (heq : absQM31 a = absQM31 b) :
    core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 a b = ok false := by
  unfold core.cmp.PartialEq.ne.trait_default
  change (do let b ← aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq a b; ok !b) = ok false
  rw [qm31_eq_canon_spec a b ca cb, decide_eq_true heq]
  simp only [bind_ok, Bool.not_true]

/-- Contract for the unchanged interpolation, boundary-sum, and polynomial-evaluation helpers
    (already proved in the carried `closure_3` suite). -/
structure PolyOpsSpec : Prop where
  interp_boundary_eval :
    ∀ (values : Array aspis_core.field.QM31 28#usize) (P : Polynomial QM31Exact),
      P.natDegree < 28 →
      (∀ j < 28, CanonQM31 values.val[j]!) →
      (∀ j : Nat, j < 28 → absQM31 values.val[j]! = P.eval (j : QM31Exact)) →
      ∃ coeffs boundary,
        host_sumcheck.interpolate values = ok coeffs ∧
        (∀ i < 28, CanonQM31 coeffs.val[i]!) ∧
        aspis_core.state_only_sumcheck.state_only_boundary_sum coeffs = ok boundary ∧
        CanonQM31 boundary ∧
        absQM31 boundary = P.eval 0 + P.eval 1 ∧
        ∀ (chal : aspis_core.field.QM31), CanonQM31 chal →
          ∃ evalOut,
            aspis_core.state_only_sumcheck.evaluate_state_only_polynomial coeffs chal = ok evalOut ∧
            CanonQM31 evalOut ∧
            absQM31 evalOut = P.eval (absQM31 chal)

/-- Per-round transcript / framing / extra-mask honesty witness for `finish_round`. -/
def FinishRoundHonest {H : Type}
    (digest : aspis_core.digest.Digest32 H)
    (transcript : r1_wire.SemanticTranscript H)
    (output : alloc.vec.Vec U8)
    (point : Array aspis_core.field.QM31 10#usize)
    (round : U32)
    (coeffs : Array aspis_core.field.QM31 28#usize)
    (transcriptOut : r1_wire.SemanticTranscript H)
    (outputOut : alloc.vec.Vec U8)
    (challenge : aspis_core.field.QM31) : Prop :=
  ∃ wv enc wire,
    host_sumcheck.wide_values coeffs = ok wv ∧
    r1_wire.encode_value_slice (Array.to_slice wv) = ok enc ∧
    r1_wire.record (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) (alloc.vec.Vec.deref enc) = ok (.Ok wire) ∧
    r1_wire.SemanticTranscript.semantic digest transcript
      (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) (alloc.vec.Vec.deref wire) =
      ok (.Ok challenge, transcriptOut) ∧
    CanonQM31 challenge ∧
    (∀ pt1, Array.update point (UScalar.cast .Usize round) challenge = ok pt1 →
      prover.check_extra_mask_challenges round pt1 = ok (.Ok ())) ∧
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 output (alloc.vec.Vec.deref wire) = ok outputOut

theorem finish_round_spec
    {H : Type}
    (digest : aspis_core.digest.Digest32 H)
    (hpoly : PolyOpsSpec)
    (transcript : r1_wire.SemanticTranscript H)
    (output : alloc.vec.Vec U8)
    (point : Array aspis_core.field.QM31 10#usize)
    (cpoint : ∀ c < 10, CanonQM31 point.val[c]!)
    (running : aspis_core.field.QM31) (crun : CanonQM31 running)
    (round : U32) (hr : round.val < 10)
    (values : Array aspis_core.field.QM31 28#usize)
    (cvals : ∀ j < 28, CanonQM31 values.val[j]!)
    (P : Polynomial QM31Exact) (hdeg : P.natDegree < 28)
    (hvals : ∀ j : Nat, j < 28 → absQM31 values.val[j]! = P.eval (j : QM31Exact))
    (hrun : absQM31 running = P.eval 0 + P.eval 1)
    (transcriptOut : r1_wire.SemanticTranscript H)
    (outputOut : alloc.vec.Vec U8)
    (challenge : aspis_core.field.QM31)
    (hhon : ∀ coeffs, host_sumcheck.interpolate values = ok coeffs →
      FinishRoundHonest digest transcript output point round coeffs transcriptOut outputOut challenge) :
    ∃ runningOut pointOut,
      host_sumcheck.finish_round digest transcript output point running round values =
        ok (.Ok runningOut, transcriptOut, outputOut, pointOut) ∧
      CanonQM31 challenge ∧
      CanonQM31 runningOut ∧
      absQM31 runningOut = P.eval (absQM31 challenge) ∧
      (∀ c < 10, CanonQM31 pointOut.val[c]!) ∧
      (∀ c < round.val, pointOut.val[c]! = point.val[c]!) ∧
      pointOut.val[round.val]! = challenge := by
  obtain ⟨coeffs, boundary, hinterp, _, hbound, cbound, abound, heval⟩ :=
    hpoly.interp_boundary_eval values P hdeg cvals hvals
  obtain ⟨wv, enc, wire, hwv, henc, hrec, hsem, cchal, hmask_all, hext⟩ :=
    hhon coeffs hinterp
  have hne_false : core.cmp.PartialEq.ne.trait_default
      aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 boundary running = ok false :=
    qm31_ne_canon_false boundary running cbound crun (abound.trans hrun.symm)
  set ridx := UScalar.cast .Usize round
  have hrcast : ridx.val = round.val := u32_cast_usize_val round
  have hplen : point.val.length = 10 := by simpa using point.property
  have hrlt : ridx.val < 10 := by omega
  have hupd_pt : ∃ pt1, Array.update point ridx challenge = ok pt1 ∧
      pt1.val = point.val.set round.val challenge := by
    simp [Array.update, hrlt]
    rw [hrcast]
  obtain ⟨pt1, hpt1_eq, hpt1_val⟩ := hupd_pt
  have hmask : prover.check_extra_mask_challenges round pt1 = ok (.Ok ()) :=
    hmask_all pt1 hpt1_eq
  have hpt1_len : pt1.val.length = 10 := by simpa using pt1.property
  have hrlt1 : ridx.val < pt1.val.length := by omega
  have hpt1_at : pt1.val[round.val]! = challenge := by
    rw [hpt1_val, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
  have hidx_pt1 : Array.index_usize pt1 ridx = ok challenge := by
    have h1 : Array.index_usize pt1 ridx = ok (pt1.val[ridx.val]!) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hrlt1]
    rw [h1, hrcast, hpt1_at]
  obtain ⟨evalOut, heval_eq, ceval, aeval⟩ := heval challenge cchal
  refine ⟨evalOut, pt1, ?_, cchal, ceval, aeval, ?_, ?_, hpt1_at⟩
  · unfold host_sumcheck.finish_round
    simp only [hinterp, hbound, hne_false, Bool.false_eq_true, ↓reduceIte, hwv, henc, hrec,
      core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]
    rw [hsem, bind_ok]
    have hstep2 : (do
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok challenge : core.result.Result _ r1_wire.Error)
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let point1 ← Array.update point ridx val1
          let r2 ← prover.check_extra_mask_challenges round point1
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let output1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 output (alloc.vec.Vec.deref wire)
            let q1 ← Array.index_usize point1 ridx
            let q2 ← aspis_core.state_only_sumcheck.evaluate_state_only_polynomial coeffs q1
            ok (core.result.Result.Ok q2, transcriptOut, output1, point1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              aspis_core.field.QM31 (core.convert.FromSame r1_wire.Error) residual
            ok (r3, transcriptOut, output, point1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            aspis_core.field.QM31 (core.convert.FromSame r1_wire.Error) residual
          ok (r2, transcriptOut, output, point)) =
        ok (core.result.Result.Ok evalOut, transcriptOut, outputOut, pt1) := by
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hpt1_eq, hmask, hext, hidx_pt1, heval_eq]
    exact hstep2
  · intro c hc
    rw [hpt1_val]
    by_cases heq : c = round.val
    · subst heq; rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega)]; exact cchal
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
      exact cpoint c hc
  · intro c hc
    rw [hpt1_val, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]

#print axioms finish_round_spec

end Pin3Fold
