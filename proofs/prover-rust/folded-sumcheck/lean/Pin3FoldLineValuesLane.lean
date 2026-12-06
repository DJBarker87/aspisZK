import Pin3FoldBase
import Pin3FoldAlgebra

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

private theorem vec_push_spec {T : Type} (v : alloc.vec.Vec T) (x : T)
    (h : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  have hlt : v.length < Usize.max := h
  simp [alloc.vec.Vec.push, hlt]

theorem cm31_mul_m31_spec (x : aspis_core.field.CM31) (s : aspis_core.field.M31)
    (cx : CanonCM31 x) (cs : CanonM31 s) :
    ∃ r, aspis_core.field.CM31.mul_m31 x s = ok r ∧
      CanonCM31 r ∧
      absCM31 r = absCM31 x * ⟨absM31 s, 0⟩ := by
  unfold aspis_core.field.CM31.mul_m31
  obtain ⟨ma, hma, cma, ama⟩ := m31_mul_spec x.a s cx.1 cs
  obtain ⟨mb, hmb, cmb, amb⟩ := m31_mul_spec x.b s cx.2 cs
  refine ⟨{ a := ma, b := mb }, by simp only [hma, hmb, bind_ok], ⟨cma, cmb⟩, ?_⟩
  ext <;> simp [absCM31, ama, amb]

theorem qm31_mul_m31_spec (x : aspis_core.field.QM31) (s : aspis_core.field.M31)
    (cx : CanonQM31 x) (cs : CanonM31 s) :
    ∃ r, aspis_core.field.QM31.mul_m31 x s = ok r ∧
      CanonQM31 r ∧
      absQM31 r = absQM31 x * (s.val : QM31Exact) := by
  unfold aspis_core.field.QM31.mul_m31
  obtain ⟨c0', hc0, cc0, ac0⟩ := cm31_mul_m31_spec x.c0 s cx.1 cs
  obtain ⟨c1', hc1, cc1, ac1⟩ := cm31_mul_m31_spec x.c1 s cx.2 cs
  refine ⟨{ c0 := c0', c1 := c1' }, by simp only [hc0, hc1, bind_ok], ⟨cc0, cc1⟩, ?_⟩
  have hcast : (s.val : QM31Exact) = ⟨⟨absM31 s, 0⟩, ⟨0, 0⟩⟩ := by
    have hcm : (s.val : CM31Exact) = ⟨absM31 s, 0⟩ := by
      ext <;> simp [absM31]
    ext
    · simp [hcm]
    · simp [hcm]
    · simp
    · simp
  rw [hcast]
  ext <;> simp [absQM31, ac0, ac1]

private theorem line_values_lane_loop_spec
    (table : Slice aspis_core.field.QM31) (base half : Usize)
    (sample : U32) (flip : Bool)
    (hsamp : CanonM31 sample)
    (hbase_bound : base.val + 2 * half.val ≤ table.val.length)
    (htab_bound : base.val + 2 * half.val < 4294967296)
    (ctab : ∀ idx < 2 * half.val, CanonQM31 table.val[base.val + idx]!)
    (n : Nat) (out : alloc.vec.Vec aspis_core.field.QM31) (i : Usize)
    (hn : i.val + n = half.val)
    (hout_bound : out.val.length + n ≤ 29 * 1024)
    (cout : ∀ q ∈ out.val, CanonQM31 q) :
    ∃ res, host_sumcheck.line_values_lane_loop table base half sample flip out i = ok res ∧
      res.val.length = out.val.length + n ∧
      (∀ q ∈ res.val, CanonQM31 q) ∧
      (∀ k < out.val.length, res.val[k]! = out.val[k]!) ∧
      ∀ k < n, absQM31 res.val[out.val.length + k]! =
        lineStep (sample.val : QM31Exact) flip half.val
          (fun idx => absQM31 table.val[base.val + idx]!) (i.val + k) := by
  induction n generalizing out i with
  | zero =>
    have hge : ¬ (i < half) := by
      intro h; have : i.val < half.val := h; omega
    have hbody : host_sumcheck.line_values_lane_loop.body table base half sample flip out i = ok (.done out) := by
      unfold host_sumcheck.line_values_lane_loop.body
      simp only [hge, ↓reduceIte]
    refine ⟨out, ?_, by omega, cout, fun k _ => rfl, fun k hk => by omega⟩
    unfold host_sumcheck.line_values_lane_loop
    exact loop_done_step _ _ _ hbody
  | succ n ih =>
    have hlt_nat : i.val < half.val := by omega
    have hlt : i < half := hlt_nat
    have hi1 : (Usize.wrapping_add base i).val = base.val + i.val :=
      usize_wrapping_add_val base i (by omega)
    have hi2 : (Usize.wrapping_add base half).val = base.val + half.val :=
      usize_wrapping_add_val base half (by omega)
    have hi3 : (Usize.wrapping_add (Usize.wrapping_add base half) i).val = base.val + half.val + i.val := by
      rw [usize_wrapping_add_val _ i (by omega), hi2]
    have hlo_lt : base.val + i.val < table.val.length := by omega
    have hhi_lt : base.val + half.val + i.val < table.val.length := by omega
    have hlo_idx : Slice.index_usize table (Usize.wrapping_add base i) = ok (table.val[base.val + i.val]!) := by
      simp [Slice.index_usize, hi1, List.getElem?_eq_getElem hlo_lt]
    have hhi_idx : Slice.index_usize table (Usize.wrapping_add (Usize.wrapping_add base half) i) =
        ok (table.val[base.val + half.val + i.val]!) := by
      simp [Slice.index_usize, hi3, List.getElem?_eq_getElem hhi_lt]
    have clo : CanonQM31 table.val[base.val + i.val]! := ctab i.val (by omega)
    have chi : CanonQM31 table.val[base.val + half.val + i.val]! := by
      have := ctab (half.val + i.val) (by omega)
      rwa [← Nat.add_assoc] at this
    obtain ⟨diff, hdiff, cdiff, adiff⟩ := qm31_sub_spec _ _ chi clo
    obtain ⟨step, hstep, cstep, astep⟩ := qm31_mul_m31_spec diff sample cdiff hsamp
    have hmax_ge : 4294967295 ≤ Usize.max := by
      rcases System.Platform.numBits_eq with h | h <;>
        simp [Usize.max, UScalar.max, Usize.numBits, UScalarTy.numBits, h]
    have h1val : (1#usize).val = 1 := rfl
    have hi4 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_val i 1#usize (by omega)
    have hval_step : ∃ q1 out1,
        host_sumcheck.line_values_lane_loop.body table base half sample flip out i =
          ok (.cont (out1, Usize.wrapping_add i 1#usize)) ∧
        out1.val = out.val ++ [q1] ∧
        CanonQM31 q1 ∧
        absQM31 q1 = lineStep (sample.val : QM31Exact) flip half.val
          (fun idx => absQM31 table.val[base.val + idx]!) i.val := by
      cases flip
      · obtain ⟨q1, hq1, cq1, aq1⟩ := qm31_add_spec _ step clo cstep
        obtain ⟨out1, hp1, hv1⟩ := vec_push_spec out q1 (by omega)
        refine ⟨q1, out1, ?_, hv1, cq1, ?_⟩
        · unfold host_sumcheck.line_values_lane_loop.body
          simp only [hlt, ↓reduceIte, hlo_idx, hhi_idx, hdiff, hstep, hq1, hp1, Bool.false_eq_true, lift, bind_ok]
        · simp only [aq1, astep, adiff, lineStep, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]
      · obtain ⟨q1, hq1, cq1, aq1⟩ := qm31_sub_spec _ step chi cstep
        obtain ⟨out1, hp1, hv1⟩ := vec_push_spec out q1 (by omega)
        refine ⟨q1, out1, ?_, hv1, cq1, ?_⟩
        · unfold host_sumcheck.line_values_lane_loop.body
          simp only [hlt, ↓reduceIte, hlo_idx, hhi_idx, hdiff, hstep, hq1, hp1, lift, bind_ok]
        · simp only [aq1, astep, adiff, lineStep, ↓reduceIte, Nat.add_assoc]
    obtain ⟨q1, out1, hbody, hv1, cq1, aq1⟩ := hval_step
    have hlen1 : out1.val.length = out.val.length + 1 := by rw [hv1, List.length_append]; simp
    have cout1 : ∀ q ∈ out1.val, CanonQM31 q := by
      intro q hq; rw [hv1] at hq; simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact cout q hq
      · exact cq1
    obtain ⟨res, hres, hres_len, cres, hres_old, hres_new⟩ :=
      ih out1 (Usize.wrapping_add i 1#usize) (by omega) (by omega) cout1
    refine ⟨res, ?_, by omega, cres, ?_, ?_⟩
    · unfold host_sumcheck.line_values_lane_loop
      exact loop_cont_step _ _ _ _ hbody hres
    · intro k hk
      rw [hres_old k (by omega), hv1, List.getElem!_append_left (h := hk)]
    · intro k hk
      cases k with
      | zero =>
        rw [Nat.add_zero, Nat.add_zero, hres_old out.val.length (by omega), hv1,
          List.getElem!_append_right (h := le_refl _)]
        simp [aq1]
      | succ k =>
        have h1 : out.val.length + (k + 1) = out1.val.length + k := by omega
        have h2 : i.val + (k + 1) = (Usize.wrapping_add i 1#usize).val + k := by omega
        rw [h1, h2]
        exact hres_new k (by omega)

theorem line_values_lane_spec
    (table : Slice aspis_core.field.QM31) (base half : Usize)
    (sample : U32) (flip : Bool)
    (hsamp : CanonM31 sample)
    (hbase_bound : base.val + 2 * half.val ≤ table.val.length)
    (htab_bound : base.val + 2 * half.val < 4294967296)
    (ctab : ∀ idx < 2 * half.val, CanonQM31 table.val[base.val + idx]!)
    (out : alloc.vec.Vec aspis_core.field.QM31)
    (hout_bound : out.val.length + half.val ≤ 29 * 1024)
    (cout : ∀ q ∈ out.val, CanonQM31 q) :
    ∃ res, host_sumcheck.line_values_lane table base half sample flip out = ok res ∧
      res.val.length = out.val.length + half.val ∧
      (∀ q ∈ res.val, CanonQM31 q) ∧
      (∀ k < out.val.length, res.val[k]! = out.val[k]!) ∧
      ∀ k < half.val, absQM31 res.val[out.val.length + k]! =
        lineStep (sample.val : QM31Exact) flip half.val
          (fun idx => absQM31 table.val[base.val + idx]!) k := by
  unfold host_sumcheck.line_values_lane
  simpa using line_values_lane_loop_spec table base half sample flip hsamp hbase_bound htab_bound
    ctab half.val out 0#usize (by simp) hout_bound cout

#print axioms qm31_mul_m31_spec
#print axioms line_values_lane_spec

end Pin3Fold
