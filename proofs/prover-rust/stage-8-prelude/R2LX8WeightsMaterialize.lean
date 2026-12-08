import R2LX8WeightsNew

/-!
# Stage 8 `Weights.materialize` Totality (Exit #10 `hval1`)
-/

noncomputable section
namespace PTOP.R2L.X8

open Aeneas Aeneas.Std Result ProverAspis Pin3Con

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem vec_index_slice_ok_x8 {α : Type} (vec : alloc.vec.Vec α) (j : Usize)
    (hjlt : j.val < vec.val.length) :
    ∃ v, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) vec j = ok v := by
  have hjlt' : j.val < vec.slice.val.length := hjlt
  exact ⟨vec.slice.val[j.val]'hjlt', by
    simp [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
      core.slice.index.Usize.index, Slice.index_usize, List.getElem?_eq_getElem hjlt']⟩

theorem vec_index_mut_slice_ok_x8 {α : Type} (vec : alloc.vec.Vec α) (j : Usize)
    (hjlt : j.val < vec.val.length) :
    ∃ v back, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) vec j = ok (v, back) ∧
      ∀ x, (back x).val.length = vec.val.length := by
  have hjlt' : j.val < vec.slice.val.length := hjlt
  refine ⟨vec.slice.val[j.val]'hjlt', fun o' => { slice := vec.slice.set j o' }, ?_, ?_⟩
  · simp [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexUsizeSlice,
      core.slice.index.Usize.index_mut, Slice.index_mut_usize, Slice.index_usize,
      List.getElem?_eq_getElem hjlt', Functor.map]
  · intro x
    change (vec.slice.set j x).val.length = vec.slice.val.length
    simp [Slice.set]

private theorem materialize_at_loop_total (platform : I1.PlatformWord64)
    (w : weights.Weights) (hw : w.variant = .S2)
    (kp : Array aspis_core.field.wide_exact.WideExact 7#usize) (j : Usize) :
    ∀ (k : Nat) (v : aspis_core.field.wide_exact.WideExact) (kind : Usize),
      kind.val + k = 7 →
      ∃ out, weights.Weights.materialize_at_loop w kp j v kind = ok out := by
  intro k
  induction k with
  | zero =>
    intro v kind hk
    have h7v : (7#usize).val = 7 := rfl
    unfold weights.Weights.materialize_at_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (kind < 7#usize) := by intro hc; change kind.val < (7#usize).val at hc; omega
    have hbody : weights.Weights.materialize_at_loop.body w kp j v kind = ok (.done v) := by
      unfold weights.Weights.materialize_at_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨v, rfl⟩
  | succ k ih =>
    intro v kind hk
    have h7v : (7#usize).val = 7 := rfl
    unfold weights.Weights.materialize_at_loop
    rw [loop.eq_def]; dsimp only
    have hlt : kind < 7#usize := by change kind.val < (7#usize).val; omega
    obtain ⟨we, hwe⟩ := array_index_ok_x8 kp kind (by rw [h7v]; omega)
    obtain ⟨q, hq⟩ := weights_raw_s2_total platform w hw kind j (by omega)
    obtain ⟨we1, hwe1⟩ := wide_exact_mul_qm31_total we q
    obtain ⟨v1, hv1⟩ := wide_exact_add_total v we1
    have hk1 : (Usize.wrapping_add kind 1#usize).val = kind.val + 1 :=
      usize_wrapping_add_one_x8 platform kind (by omega)
    have hbody : weights.Weights.materialize_at_loop.body w kp j v kind =
        ok (.cont (v1, Usize.wrapping_add kind 1#usize)) := by
      unfold weights.Weights.materialize_at_loop.body
      simp only [hlt, ↓reduceIte, hwe, hq, hwe1, hv1, lift, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih v1 (Usize.wrapping_add kind 1#usize) (by omega)

private theorem materialize_loop_total (platform : I1.PlatformWord64)
    (w : weights.Weights) (hw : w.variant = .S2)
    (kp : Array aspis_core.field.wide_exact.WideExact 7#usize) :
    ∀ (k : Nat) (vec : alloc.vec.Vec aspis_core.field.wide_exact.WideExact) (j : Usize),
      vec.val.length = 1024 → j.val + k = 1024 →
      ∃ out, weights.Weights.materialize_loop w kp vec j = ok out ∧ out.val.length = 1024 := by
  intro k
  induction k with
  | zero =>
    intro vec j hlen hj
    unfold weights.Weights.materialize_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (j < alloc.vec.Vec.len vec) := by
      intro hc; change j.val < vec.val.length at hc; omega
    have hbody : weights.Weights.materialize_loop.body w kp vec j = ok (.done vec) := by
      unfold weights.Weights.materialize_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨vec, rfl, hlen⟩
  | succ k ih =>
    intro vec j hlen hj
    have h0v : (0#usize).val = 0 := rfl
    unfold weights.Weights.materialize_loop
    rw [loop.eq_def]; dsimp only
    have hlt : j < alloc.vec.Vec.len vec := by change j.val < vec.val.length; omega
    obtain ⟨we, hwe'⟩ := vec_index_slice_ok_x8 vec j (by omega)
    obtain ⟨we1, hwe1⟩ : ∃ we1, weights.Weights.materialize_at w kp j we = ok we1 := by
      unfold weights.Weights.materialize_at
      exact materialize_at_loop_total platform w hw kp j 7 we 0#usize (by omega)
    obtain ⟨_, back, him', hback_len⟩ := vec_index_mut_slice_ok_x8 vec j (by omega)
    have hj1v : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_wrapping_add_one_x8 platform j (by omega)
    have hbody : weights.Weights.materialize_loop.body w kp vec j =
        ok (.cont (back we1, Usize.wrapping_add j 1#usize)) := by
      unfold weights.Weights.materialize_loop.body
      simp only [hlt, ↓reduceIte, hwe', hwe1, him', lift, bind_ok]
      rfl
    rw [hbody]; simp only [bind_ok]
    exact ih (back we1) (Usize.wrapping_add j 1#usize)
      (by rw [hback_len we1, hlen]) (by omega)

/-- Exit #10 (`hval1`): `weights.Weights.materialize w kappa` returns `ok (.Ok val1)`
with `val1.val.length = 1024`. -/
theorem weights_materialize_s2_total (platform : I1.PlatformWord64)
    (w : weights.Weights) (hw : w.variant = .S2)
    (kappa : aspis_core.field.wide_exact.WideExact)
    (htry : ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) 1024#usize = ok (.Ok (), out) ∧
      out.val = []) :
    ∃ val1, weights.Weights.materialize w kappa = ok (.Ok val1) ∧ val1.val.length = 1024 := by
  have h7v : (7#usize).val = 7 := rfl
  have h0v : (0#usize).val = 0 := rfl
  have h1024 : (1024#usize).val = 1024 := rfl
  unfold weights.Weights.materialize
  obtain ⟨kp, hkp⟩ := weights_powers_total platform 7#usize (by omega) kappa
  obtain ⟨v, hv, hvlen⟩ := heap_filled_total
    aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy
    (fun _ => rfl) 1024#usize aspis_core.field.wide_exact.WideExact.ZERO htry
  obtain ⟨val1, hval1, hval1_len⟩ := materialize_loop_total platform w hw kp 1024 v 0#usize
    (by rw [hvlen, h1024]) (by omega)
  simp only [hkp, hv, hval1, bind_ok]
  exact ⟨val1, rfl, hval1_len⟩

#print axioms vec_index_slice_ok_x8
#print axioms vec_index_mut_slice_ok_x8
#print axioms weights_materialize_s2_total

end PTOP.R2L.X8
end
