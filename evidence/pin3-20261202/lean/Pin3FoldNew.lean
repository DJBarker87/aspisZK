import Pin3FoldBase

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

private theorem qm31_clone_id (q : aspis_core.field.QM31) :
    aspis_core.field.QM31.Insts.CoreCloneClone.clone q = ok q := rfl

private theorem list_clone_qm31 (l : List aspis_core.field.QM31) :
    List.clone aspis_core.field.QM31.Insts.CoreCloneClone.clone l = ok ⟨l, rfl⟩ := by
  unfold List.clone
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_with_length, qm31_clone_id, ih, bind_ok, Functor.map]

private theorem vec_extend_from_slice_qm31
    (v : alloc.vec.Vec aspis_core.field.QM31) (s : Slice aspis_core.field.QM31)
    (h : v.length + s.length ≤ Usize.max) :
    ∃ v', alloc.vec.Vec.extend_from_slice aspis_core.field.QM31.Insts.CoreCloneClone v s = ok v' ∧
      v'.val = v.val ++ s.val := by
  simp [alloc.vec.Vec.extend_from_slice, Slice.clone, h,
    aspis_core.field.QM31.Insts.CoreCloneClone, list_clone_qm31, bind_ok]

private theorem vec_clone_qm31 (v : alloc.vec.Vec aspis_core.field.QM31) :
    alloc.vec.CloneVec.clone aspis_core.field.QM31.Insts.CoreCloneClone v = ok v := by
  cases v with | mk s =>
  cases s with | mk l hl =>
  unfold alloc.vec.CloneVec.clone Slice.clone
  simp [aspis_core.field.QM31.Insts.CoreCloneClone, list_clone_qm31, bind_ok]

private theorem folded_new_loop_spec
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (n : Nat) (lane : Usize) (plain : alloc.vec.Vec aspis_core.field.QM31)
    (hn : lane.val + n = 29)
    (hlen : plain.val.length = lane.val * 1024)
    (hacc : ∀ l row, l < lane.val → row < 1024 →
      plain.val[l * 1024 + row]! = (columns.val[l]!).val[row]!) :
    ∃ out, host_sumcheck.Folded.new_loop columns plain lane = ok out ∧
      out.val.length = 29 * 1024 ∧
      ∀ l row, l < 29 → row < 1024 →
        out.val[l * 1024 + row]! = (columns.val[l]!).val[row]! := by
  induction n generalizing lane plain with
  | zero =>
    have hge : ¬ (lane < 29#usize) := by
      intro h; have : lane.val < 29 := h; omega
    have hbody : host_sumcheck.Folded.new_loop.body columns plain lane = ok (.done plain) := by
      unfold host_sumcheck.Folded.new_loop.body
      simp only [hge, ↓reduceIte]
    refine ⟨plain, ?_, by omega, fun l row hl hr => hacc l row (by omega) hr⟩
    unfold host_sumcheck.Folded.new_loop
    exact loop_done_step _ _ _ hbody
  | succ n ih =>
    have hlt : lane < 29#usize := by change lane.val < 29; omega
    have hclen_eq : columns.val.length = 29 := by simpa using columns.property
    have hclen : lane.val < columns.val.length := by omega
    have hidx : Array.index_usize columns lane = ok (columns.val[lane.val]!) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hclen]
    have hvlen : (columns.val[lane.val]!).val.length = 1024 := hcols lane.val (by omega)
    have hmax : plain.length + (alloc.vec.Vec.deref (columns.val[lane.val]!)).length ≤ Usize.max := by
      have hmax_ge : 4294967295 ≤ Usize.max := by
        rcases System.Platform.numBits_eq with h | h <;>
          simp [Usize.max, UScalar.max, Usize.numBits, UScalarTy.numBits, h]
      have h1 : plain.length = lane.val * 1024 := hlen
      have h2 : (alloc.vec.Vec.deref (columns.val[lane.val]!)).length = 1024 := by
        simpa [alloc.vec.Vec.deref] using hvlen
      omega
    obtain ⟨plain1, hext, hval1⟩ := vec_extend_from_slice_qm31 plain
      (alloc.vec.Vec.deref (columns.val[lane.val]!)) hmax
    have h1val : (1#usize).val = 1 := rfl
    have hstep_val : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
      usize_wrapping_add_val lane 1#usize (by omega)
    have hbody : host_sumcheck.Folded.new_loop.body columns plain lane =
        ok (.cont (plain1, Usize.wrapping_add lane 1#usize)) := by
      unfold host_sumcheck.Folded.new_loop.body
      simp only [hlt, ↓reduceIte, hidx, hext, lift, bind_ok]
    have hderef_val : (alloc.vec.Vec.deref (columns.val[lane.val]!)).val = (columns.val[lane.val]!).val := by
      simp [alloc.vec.Vec.deref]
    have hlen1 : plain1.val.length = (Usize.wrapping_add lane 1#usize).val * 1024 := by
      rw [hval1, List.length_append, hlen, hstep_val, hderef_val, hvlen]; ring
    have hacc1 : ∀ l row, l < (Usize.wrapping_add lane 1#usize).val → row < 1024 →
        plain1.val[l * 1024 + row]! = (columns.val[l]!).val[row]! := by
      intro l row hl hr
      rw [hval1]
      by_cases hltl : l < lane.val
      · have hpos : l * 1024 + row < plain.val.length := by rw [hlen]; nlinarith
        rw [List.getElem!_append_left (h := hpos)]
        exact hacc l row hltl hr
      · have heql : l = lane.val := by omega
        subst heql
        have hgep : plain.val.length ≤ lane.val * 1024 + row := by rw [hlen]; omega
        rw [List.getElem!_append_right (h := hgep), hlen]
        have hsub : lane.val * 1024 + row - lane.val * 1024 = row := by omega
        rw [hsub, hderef_val]
    obtain ⟨out, hout, houtlen, houtacc⟩ := ih (Usize.wrapping_add lane 1#usize) plain1 (by omega) hlen1 hacc1
    refine ⟨out, ?_, houtlen, houtacc⟩
    unfold host_sumcheck.Folded.new_loop
    exact loop_cont_step _ _ _ _ hbody hout

theorem folded_new_spec
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns) :
    ∃ f, host_sumcheck.Folded.new columns = ok f ∧
      f.size = 1024#usize ∧
      f.plain.val.length = 29 * 1024 ∧
      f.absorbed = f.plain ∧
      ∀ lane row, lane < 29 → row < 1024 →
        f.plain.val[lane * 1024 + row]! = (columns.val[lane]!).val[row]! := by
  unfold host_sumcheck.Folded.new
  simp only [lift, bind_ok]
  set cap := Usize.wrapping_mul 29#usize 1024#usize
  set plain0 := alloc.vec.Vec.with_capacity aspis_core.field.QM31 cap
  have hlen0 : plain0.val.length = (0#usize).val * 1024 := by
    simp [plain0, alloc.vec.Vec.with_capacity]
  obtain ⟨plain1, hloop, hlen1, hacc1⟩ := folded_new_loop_spec columns hcols 29 0#usize plain0
    (by simp) hlen0 (fun l _ hl _ => by exfalso; exact Nat.not_lt_zero l hl)
  refine ⟨{ plain := plain1, absorbed := plain1, size := 1024#usize }, ?_, rfl, hlen1, rfl, hacc1⟩
  simp only [hloop, vec_clone_qm31, bind_ok]

#print axioms folded_new_spec

end Pin3Fold
