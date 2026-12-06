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

private theorem fold_lane_loop_spec
    (table : Slice aspis_core.field.QM31) (base half : Usize)
    (r : aspis_core.field.QM31) (cr : CanonQM31 r)
    (hbase_bound : base.val + 2 * half.val ≤ table.val.length)
    (htab_bound : base.val + 2 * half.val < 4294967296)
    (ctab : ∀ idx < 2 * half.val, CanonQM31 table.val[base.val + idx]!)
    (n : Nat) (out : alloc.vec.Vec aspis_core.field.QM31) (i : Usize)
    (hn : i.val + n = half.val)
    (hout_bound : out.val.length + n ≤ 29 * 1024)
    (cout : ∀ q ∈ out.val, CanonQM31 q) :
    ∃ res, host_sumcheck.fold_lane_loop table base half r out i = ok res ∧
      res.val.length = out.val.length + n ∧
      (∀ q ∈ res.val, CanonQM31 q) ∧
      (∀ k < out.val.length, res.val[k]! = out.val[k]!) ∧
      ∀ k < n, absQM31 res.val[out.val.length + k]! =
        foldStep (absQM31 r) half.val
          (fun idx => absQM31 table.val[base.val + idx]!) (i.val + k) := by
  induction n generalizing out i with
  | zero =>
    have hge : ¬ (i < half) := by
      intro h; have : i.val < half.val := h; omega
    have hbody : host_sumcheck.fold_lane_loop.body table base half r out i = ok (.done out) := by
      unfold host_sumcheck.fold_lane_loop.body
      simp only [hge, ↓reduceIte]
    refine ⟨out, ?_, by omega, cout, fun k _ => rfl, fun k hk => by omega⟩
    unfold host_sumcheck.fold_lane_loop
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
    obtain ⟨q, hq, cq, aq⟩ := qm31_sub_spec _ _ chi clo
    obtain ⟨q1, hq1, cq1, aq1⟩ := qm31_mul_spec r q cr cq
    obtain ⟨q2, hq2, cq2, aq2⟩ := qm31_add_spec _ q1 clo cq1
    have hmax_ge : 4294967295 ≤ Usize.max := by
      rcases System.Platform.numBits_eq with h | h <;>
        simp [Usize.max, UScalar.max, Usize.numBits, UScalarTy.numBits, h]
    obtain ⟨out1, hp1, hv1⟩ := vec_push_spec out q2 (by omega)
    have h1val : (1#usize).val = 1 := rfl
    have hi4 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_val i 1#usize (by omega)
    have hbody : host_sumcheck.fold_lane_loop.body table base half r out i =
        ok (.cont (out1, Usize.wrapping_add i 1#usize)) := by
      unfold host_sumcheck.fold_lane_loop.body
      simp only [hlt, ↓reduceIte, hlo_idx, hhi_idx, hq, hq1, hq2, hp1, lift, bind_ok]
    have hlen1 : out1.val.length = out.val.length + 1 := by rw [hv1, List.length_append]; simp
    have cout1 : ∀ x ∈ out1.val, CanonQM31 x := by
      intro x hx; rw [hv1] at hx; simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact cout x hx
      · exact cq2
    obtain ⟨res, hres, hres_len, cres, hres_old, hres_new⟩ :=
      ih out1 (Usize.wrapping_add i 1#usize) (by omega) (by omega) cout1
    refine ⟨res, ?_, by omega, cres, ?_, ?_⟩
    · unfold host_sumcheck.fold_lane_loop
      exact loop_cont_step _ _ _ _ hbody hres
    · intro k hk
      rw [hres_old k (by omega), hv1, List.getElem!_append_left (h := hk)]
    · intro k hk
      cases k with
      | zero =>
        rw [Nat.add_zero, Nat.add_zero, hres_old out.val.length (by omega), hv1,
          List.getElem!_append_right (h := le_refl _)]
        simp only [Nat.sub_self, List.getElem!_cons_zero, aq2, aq1, aq, foldStep, Nat.add_assoc]
      | succ k =>
        have h1 : out.val.length + (k + 1) = out1.val.length + k := by omega
        have h2 : i.val + (k + 1) = (Usize.wrapping_add i 1#usize).val + k := by omega
        rw [h1, h2]
        exact hres_new k (by omega)

theorem fold_lane_spec
    (table : Slice aspis_core.field.QM31) (base half : Usize)
    (r : aspis_core.field.QM31) (cr : CanonQM31 r)
    (hbase_bound : base.val + 2 * half.val ≤ table.val.length)
    (htab_bound : base.val + 2 * half.val < 4294967296)
    (ctab : ∀ idx < 2 * half.val, CanonQM31 table.val[base.val + idx]!)
    (out : alloc.vec.Vec aspis_core.field.QM31)
    (hout_bound : out.val.length + half.val ≤ 29 * 1024)
    (cout : ∀ q ∈ out.val, CanonQM31 q) :
    ∃ res, host_sumcheck.fold_lane table base half r out = ok res ∧
      res.val.length = out.val.length + half.val ∧
      (∀ q ∈ res.val, CanonQM31 q) ∧
      (∀ k < out.val.length, res.val[k]! = out.val[k]!) ∧
      ∀ k < half.val, absQM31 res.val[out.val.length + k]! =
        foldStep (absQM31 r) half.val
          (fun idx => absQM31 table.val[base.val + idx]!) k := by
  unfold host_sumcheck.fold_lane
  simpa using fold_lane_loop_spec table base half r cr hbase_bound htab_bound
    ctab half.val out 0#usize (by simp) hout_bound cout

#print axioms fold_lane_spec

end Pin3Fold
