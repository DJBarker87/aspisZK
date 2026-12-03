import Pin3FoldBase
import Pin3FoldAlgebra
import Pin3FoldSetSuffix
import Pin3FoldFoldedClaims

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

def stmtPoint (z : Nat → QM31Exact) (k : Fin 3) : Nat → QM31Exact :=
  match k.val with
  | 0 => z
  | 1 => succPoint 10 z
  | _ => absorbedPoint z

def ComposeSpec {F : Type}
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact) : Prop :=
  ∀ (f : F) (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (pt : Array aspis_core.field.QM31 10#usize),
    (∀ k < 3, ∀ l < 29, CanonQM31 (claims.val[k]!).val[l]!) →
    (∀ c < 10, CanonQM31 pt.val[c]!) →
    ∃ val f', inst.call_mut f (claims, pt) = ok (.Ok val, f') ∧
      CanonQM31 val ∧
      absQM31 val = evalCompose
        (fun k l => absQM31 (claims.val[k.val]!).val[l.val]!)
        (fun c => absQM31 pt.val[c.val]!)

private theorem folded_sample_sum_loop_spec
    {F : Type}
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (hcompose : ComposeSpec inst evalCompose)
    (plain absorbed : Slice aspis_core.field.QM31)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (round remaining : U32) (half flips : Usize)
    (hrr : round.val + 1 + remaining.val = 10)
    (hhalf : half.val = 2 ^ (9 - round.val))
    (hflips : flips.val = absorbedFlips round.val)
    (cs : Nat → QM31Exact) (s : QM31Exact)
    (hplen : plain.val.length = 29 * half.val)
    (cplain : ∀ i < 29 * half.val, CanonQM31 plain.val[i]!)
    (hplain : ∀ l < 29, ∀ idx < half.val,
      absQM31 plain.val[l * half.val + idx]! =
        lineStep s false half.val (foldPrefix 10 (fun row => absQM31 (columns.val[l]!).val[row]!) cs round.val) idx)
    (halen : absorbed.val.length = 29 * half.val)
    (cabs : ∀ i < 29 * half.val, CanonQM31 absorbed.val[i]!)
    (habs : ∀ l < 29, ∀ idx < half.val,
      absQM31 absorbed.val[l * half.val + idx]! =
        lineStep s (decide (round.val = 6 ∨ round.val = 7)) half.val
          (foldPrefix 10 (fun row => absQM31 (columns.val[l]!).val[row]!) (absorbedPoint cs) round.val) idx)
    (n : Nat) (point : Array aspis_core.field.QM31 10#usize) (compose : F)
    (value : aspis_core.field.QM31) (assignment : Usize)
    (hn : assignment.val + n = half.val)
    (cpoint : ∀ c < 10, CanonQM31 point.val[c]!)
    (hpref : ∀ c < round.val, absQM31 point.val[c]! = cs c)
    (hcur : absQM31 point.val[round.val]! = s)
    (cval : CanonQM31 value)
    (hval : absQM31 value = ∑ a ∈ Finset.range assignment.val,
      evalCompose
        (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
          (stmtPoint (samplePoint 10 cs round.val s a) k))
        (fun c => samplePoint 10 cs round.val s a c.val)) :
    ∃ valOut pointOut composeOut,
      host_sumcheck.folded_sample_sum_loop inst plain absorbed columns point round remaining half flips compose value assignment =
        ok (.Ok valOut, pointOut, composeOut) ∧
      CanonQM31 valOut ∧
      (∀ c < 10, CanonQM31 pointOut.val[c]!) ∧
      (∀ c ≤ round.val, pointOut.val[c]! = point.val[c]!) ∧
      absQM31 valOut = ∑ a ∈ Finset.range (2 ^ (9 - round.val)),
        evalCompose
          (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
            (stmtPoint (samplePoint 10 cs round.val s a) k))
          (fun c => samplePoint 10 cs round.val s a c.val) := by
  induction n generalizing point compose value assignment with
  | zero =>
    have hge : ¬ (assignment < half) := by
      intro h; have : assignment.val < half.val := h; omega
    have hbody : host_sumcheck.folded_sample_sum_loop.body inst plain absorbed columns round remaining half flips point compose value assignment =
        ok (.done (.Ok value, point, compose)) := by
      unfold host_sumcheck.folded_sample_sum_loop.body
      simp only [hge, ↓reduceIte]
    refine ⟨value, point, compose, ?_, cval, cpoint, fun c _ => rfl, ?_⟩
    · unfold host_sumcheck.folded_sample_sum_loop
      exact loop_done_step _ _ _ hbody
    · have : assignment.val = 2 ^ (9 - round.val) := by omega
      rwa [← this]
  | succ n ih =>
    have hlt_nat : assignment.val < half.val := by omega
    have hlt : assignment < half := hlt_nat
    obtain ⟨point1, hss, cpoint1, hpref1, hpt1⟩ :=
      set_suffix_spec point round remaining assignment hrr cpoint cs s hpref hcur
    obtain ⟨claims, hcl, cclaims, acl0, acl1, acl2⟩ :=
      folded_claims_spec plain absorbed columns hcols ccols point1 cpoint1 round.val (by omega)
        cs s half flips assignment hhalf hflips hlt_nat hpt1 hplen cplain hplain halen cabs habs
    obtain ⟨val, compose1, hcall, cval_step, aval_step⟩ := hcompose compose claims point1 cclaims cpoint1
    obtain ⟨value1, hadd, cval1, aval1⟩ := qm31_add_spec value val cval cval_step
    have hpow_le : half.val ≤ 512 := by
      rw [hhalf]
      have h1 : 2 ^ (9 - round.val) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h1val : (1#usize).val = 1 := rfl
    have ha1_val : (Usize.wrapping_add assignment 1#usize).val = assignment.val + 1 :=
      usize_wrapping_add_val assignment 1#usize (by omega)
    have hbody : host_sumcheck.folded_sample_sum_loop.body inst plain absorbed columns round remaining half flips point compose value assignment =
        ok (.cont (point1, compose1, value1, Usize.wrapping_add assignment 1#usize)) := by
      unfold host_sumcheck.folded_sample_sum_loop.body
      simp only [hlt, ↓reduceIte, hss, hcl, hcall, lift, bind_ok]
      have hcf : (do
          let cf ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok val : core.result.Result _ r1_wire.Error)
          match cf with
          | core.ops.control_flow.ControlFlow.Continue v =>
            let v1 ← aspis_core.field.QM31.add value v
            ok (ControlFlow.cont (point1, compose1, v1, Usize.wrapping_add assignment 1#usize))
          | core.ops.control_flow.ControlFlow.Break res =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              aspis_core.field.QM31 (core.convert.FromSame r1_wire.Error) res
            ok (ControlFlow.done (r1, point1, compose1))) =
          ok (ControlFlow.cont (point1, compose1, value1, Usize.wrapping_add assignment 1#usize)) := by
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hadd]
      exact hcf
    have hterm_eq : absQM31 val =
        evalCompose
          (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
            (stmtPoint (samplePoint 10 cs round.val s assignment.val) k))
          (fun c => samplePoint 10 cs round.val s assignment.val c.val) := by
      rw [aval_step]
      have hf1 : (fun k : Fin 3 => fun l : Fin 29 => absQM31 (claims.val[k.val]!).val[l.val]!) =
          (fun k : Fin 3 => fun l : Fin 29 =>
            mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
              (stmtPoint (samplePoint 10 cs round.val s assignment.val) k)) := by
        funext k l
        match k with
        | ⟨0, _⟩ => exact acl0 l.val l.isLt
        | ⟨1, _⟩ => exact acl1 l.val l.isLt
        | ⟨2, _⟩ => exact acl2 l.val l.isLt
      have hf2 : (fun c : Fin 10 => absQM31 point1.val[c.val]!) =
          (fun c : Fin 10 => samplePoint 10 cs round.val s assignment.val c.val) := by
        funext c; exact hpt1 c.val c.isLt
      rw [hf1, hf2]
    have hval1 : absQM31 value1 = ∑ a ∈ Finset.range (Usize.wrapping_add assignment 1#usize).val,
        evalCompose
          (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
            (stmtPoint (samplePoint 10 cs round.val s a) k))
          (fun c => samplePoint 10 cs round.val s a c.val) := by
      rw [ha1_val, Finset.sum_range_succ, aval1, hval, hterm_eq]
    have hpref1' : ∀ c < round.val, absQM31 point1.val[c]! = cs c := by
      intro c hc; rw [hpref1 c (by omega)]; exact hpref c hc
    have hcur1' : absQM31 point1.val[round.val]! = s := by
      rw [hpref1 round.val (le_refl _)]; exact hcur
    obtain ⟨valOut, pointOut, composeOut, hrec, cvOut, cpOut, hpOut, avOut⟩ :=
      ih point1 compose1 value1 (Usize.wrapping_add assignment 1#usize) (by omega)
        cpoint1 hpref1' hcur1' cval1 hval1
    refine ⟨valOut, pointOut, composeOut, ?_, cvOut, cpOut, fun c hc => (hpOut c hc).trans (hpref1 c hc), avOut⟩
    unfold host_sumcheck.folded_sample_sum_loop
    exact loop_cont_step _ _ _ _ hbody hrec

theorem folded_sample_sum_spec
    {F : Type}
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (evalCompose : (Fin 3 → Fin 29 → QM31Exact) → (Fin 10 → QM31Exact) → QM31Exact)
    (hcompose : ComposeSpec inst evalCompose)
    (plain absorbed : Slice aspis_core.field.QM31)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (point : Array aspis_core.field.QM31 10#usize)
    (cpoint : ∀ c < 10, CanonQM31 point.val[c]!)
    (round remaining : U32) (half flips : Usize) (compose : F)
    (hrr : round.val + 1 + remaining.val = 10)
    (hhalf : half.val = 2 ^ (9 - round.val))
    (hflips : flips.val = absorbedFlips round.val)
    (cs : Nat → QM31Exact) (s : QM31Exact)
    (hpref : ∀ c < round.val, absQM31 point.val[c]! = cs c)
    (hcur : absQM31 point.val[round.val]! = s)
    (hplen : plain.val.length = 29 * half.val)
    (cplain : ∀ i < 29 * half.val, CanonQM31 plain.val[i]!)
    (hplain : ∀ l < 29, ∀ idx < half.val,
      absQM31 plain.val[l * half.val + idx]! =
        lineStep s false half.val (foldPrefix 10 (fun row => absQM31 (columns.val[l]!).val[row]!) cs round.val) idx)
    (halen : absorbed.val.length = 29 * half.val)
    (cabs : ∀ i < 29 * half.val, CanonQM31 absorbed.val[i]!)
    (habs : ∀ l < 29, ∀ idx < half.val,
      absQM31 absorbed.val[l * half.val + idx]! =
        lineStep s (decide (round.val = 6 ∨ round.val = 7)) half.val
          (foldPrefix 10 (fun row => absQM31 (columns.val[l]!).val[row]!) (absorbedPoint cs) round.val) idx) :
    ∃ valOut pointOut composeOut,
      host_sumcheck.folded_sample_sum inst plain absorbed columns point round remaining half flips compose =
        ok (.Ok valOut, pointOut, composeOut) ∧
      CanonQM31 valOut ∧
      (∀ c < 10, CanonQM31 pointOut.val[c]!) ∧
      (∀ c ≤ round.val, pointOut.val[c]! = point.val[c]!) ∧
      absQM31 valOut = ∑ a ∈ Finset.range (2 ^ (9 - round.val)),
        evalCompose
          (fun k l => mle 10 (fun row => absQM31 (columns.val[l.val]!).val[row]!)
            (stmtPoint (samplePoint 10 cs round.val s a) k))
          (fun c => samplePoint 10 cs round.val s a c.val) := by
  unfold host_sumcheck.folded_sample_sum
  exact folded_sample_sum_loop_spec inst evalCompose hcompose plain absorbed columns hcols ccols
    round remaining half flips hrr hhalf hflips cs s hplen cplain hplain halen cabs habs
    half.val point compose aspis_core.field.QM31.ZERO 0#usize (by simp) cpoint hpref hcur
    qm31_zero_canon (by simp [qm31_zero_abs])

#print axioms folded_sample_sum_spec

end Pin3Fold
