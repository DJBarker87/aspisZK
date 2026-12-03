import Pin3FoldBase

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
local instance : Inhabited aspis_core.field.M31 := ⟨aspis_core.field.M31.ZERO⟩

private theorem vec_push_spec {T : Type} (v : alloc.vec.Vec T) (x : T)
    (h : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  have hlt : v.length < Usize.max := h
  simp [alloc.vec.Vec.push, hlt]

private theorem list_clone_qm31 (l : List aspis_core.field.QM31) :
    List.clone aspis_core.field.QM31.Insts.CoreCloneClone.clone l = ok ⟨l, rfl⟩ := by
  unfold List.clone
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hcl : aspis_core.field.QM31.Insts.CoreCloneClone.clone x = ok x := rfl
    simp [List.mapM_with_length, hcl, ih, bind_ok, Functor.map]

private theorem slice_to_vec_qm31 (s : Slice aspis_core.field.QM31) :
    ∃ v, alloc.slice.Slice.to_vec aspis_core.field.QM31.Insts.CoreCloneClone s = ok v ∧
      v.val = s.val := by
  unfold alloc.slice.Slice.to_vec
  simp [Slice.clone, aspis_core.field.QM31.Insts.CoreCloneClone, list_clone_qm31, bind_ok]
  rfl

private theorem noncanonical_column_loop_total
    (v : alloc.vec.Vec aspis_core.field.M31) (hv : v.val.length = 1024)
    (n : Nat) (rejected : Bool) (j : Usize) (hn : j.val + n = 1024) :
    ∃ b : Bool, host_semantic.noncanonical_column_loop v rejected j = ok b := by
  induction n generalizing rejected j with
  | zero =>
    have hge : ¬ (j < alloc.vec.Vec.len v) := by
      intro h; have : j.val < v.val.length := h; omega
    have hbody : host_semantic.noncanonical_column_loop.body v rejected j = ok (.done rejected) := by
      unfold host_semantic.noncanonical_column_loop.body
      simp only [hge, ↓reduceIte]
    exact ⟨rejected, by unfold host_semantic.noncanonical_column_loop; exact loop_done_step _ _ _ hbody⟩
  | succ n ih =>
    have hlt_nat : j.val < v.val.length := by omega
    have hlt : j < alloc.vec.Vec.len v := hlt_nat
    cases rejected
    · have hlt_s : j.val < v.slice.val.length := hlt_nat
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v j =
          ok (v.val[j.val]!) := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt_nat]
        simp [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice, alloc.vec.Vec.deref,
          Slice.index_usize, List.getElem?_eq_getElem hlt_s]
        rfl
      set rej1 : Bool := if v.val[j.val]! >= aspis_core.field.P then true else false
      have hrej1 : (if v.val[j.val]! >= aspis_core.field.P then ok true else ok false) = ok rej1 := by
        dsimp only [rej1]; split_ifs <;> rfl
      have h1val : (1#usize).val = 1 := rfl
      have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
        usize_wrapping_add_val j 1#usize (by omega)
      have hbody : host_semantic.noncanonical_column_loop.body v false j =
          ok (.cont (rej1, Usize.wrapping_add j 1#usize)) := by
        unfold host_semantic.noncanonical_column_loop.body
        simp only [hlt, ↓reduceIte, Bool.false_eq_true, hidx, hrej1, lift, bind_ok]
      obtain ⟨b, hb⟩ := ih rej1 (Usize.wrapping_add j 1#usize) (by omega)
      exact ⟨b, by unfold host_semantic.noncanonical_column_loop; exact loop_cont_step _ _ _ _ hbody hb⟩
    · have hbody : host_semantic.noncanonical_column_loop.body v true j = ok (.done true) := by
        unfold host_semantic.noncanonical_column_loop.body
        simp only [hlt, ↓reduceIte]
      exact ⟨true, by unfold host_semantic.noncanonical_column_loop; exact loop_done_step _ _ _ hbody⟩

theorem noncanonical_column_ne_1024
    (v : alloc.vec.Vec aspis_core.field.M31) (hne : v.val.length ≠ 1024) :
    host_semantic.noncanonical_column v = ok true := by
  unfold host_semantic.noncanonical_column
  have hbne : (alloc.vec.Vec.len v != 1024#usize) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro heq
    apply hne
    have := congrArg UScalar.val heq
    simpa [alloc.vec.Vec.len] using this
  simp only [hbne, ↓reduceIte]

private theorem noncanonical_inputs_loop0_true
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize) (i : Usize) :
    host_semantic.noncanonical_inputs_loop0 c1 true i = ok true := by
  unfold host_semantic.noncanonical_inputs_loop0
  apply loop_done_step
  unfold host_semantic.noncanonical_inputs_loop0.body
  by_cases h : i < 26#usize <;> simp [h]

private theorem noncanonical_inputs_loop1_true
    (d : Array aspis_core.field.QM31 1024#usize) (j : Usize) :
    host_semantic.noncanonical_inputs_loop1 d true j = ok true := by
  unfold host_semantic.noncanonical_inputs_loop1
  apply loop_done_step
  unfold host_semantic.noncanonical_inputs_loop1.body
  by_cases h : j < 1024#usize <;> simp [h]

private theorem noncanonical_inputs_loop2_true
    (g : Array aspis_core.field.QM31 1024#usize) (j : Usize) :
    host_semantic.noncanonical_inputs_loop2 g true j = ok true := by
  unfold host_semantic.noncanonical_inputs_loop2
  apply loop_done_step
  unfold host_semantic.noncanonical_inputs_loop2.body
  by_cases h : j < 1024#usize <;> simp [h]

private theorem noncanonical_inputs_loop0_bad_len
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (n : Nat) (i : Usize) (hn : i.val + n = 26)
    (hbad : ∃ l, i.val ≤ l ∧ l < 26 ∧ (c1.val[l]!).val.length ≠ 1024) :
    host_semantic.noncanonical_inputs_loop0 c1 false i = ok true := by
  induction n generalizing i with
  | zero =>
    rcases hbad with ⟨l, h1, h2, _⟩; omega
  | succ n ih =>
    have hlt_nat : i.val < 26 := by omega
    have hlt : i < 26#usize := hlt_nat
    have hclen : c1.val.length = 26 := by simpa using c1.property
    have hilt : i.val < c1.val.length := by omega
    have hidx : Array.index_usize c1 i = ok (c1.val[i.val]!) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hilt]
    have h1val : (1#usize).val = 1 := rfl
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_val i 1#usize (by omega)
    by_cases hne : (c1.val[i.val]!).val.length ≠ 1024
    · have hnc := noncanonical_column_ne_1024 c1.val[i.val]! hne
      have hbody : host_semantic.noncanonical_inputs_loop0.body c1 false i =
          ok (.cont (true, Usize.wrapping_add i 1#usize)) := by
        unfold host_semantic.noncanonical_inputs_loop0.body
        simp only [hlt, ↓reduceIte, Bool.false_eq_true, hidx, hnc, lift, bind_ok]
      unfold host_semantic.noncanonical_inputs_loop0
      exact loop_cont_step _ _ _ _ hbody (noncanonical_inputs_loop0_true c1 _)
    · push_neg at hne
      obtain ⟨b, hb⟩ := noncanonical_column_loop_total c1.val[i.val]! hne 1024 false 0#usize (by simp)
      have hnc : host_semantic.noncanonical_column c1.val[i.val]! = ok b := by
        unfold host_semantic.noncanonical_column
        have hbne : (alloc.vec.Vec.len c1.val[i.val]! != 1024#usize) = false := by
          cases h : (alloc.vec.Vec.len c1.val[i.val]! != 1024#usize)
          · rfl
          · exfalso
            rw [bne_iff_ne] at h
            apply h
            apply UScalar.eq_of_val_eq
            simpa [alloc.vec.Vec.len] using hne
        simp only [hbne, Bool.false_eq_true, ↓reduceIte, hb]
      cases b
      · have hbody : host_semantic.noncanonical_inputs_loop0.body c1 false i =
            ok (.cont (false, Usize.wrapping_add i 1#usize)) := by
          unfold host_semantic.noncanonical_inputs_loop0.body
          simp only [hlt, ↓reduceIte, Bool.false_eq_true, hidx, hnc, lift, bind_ok]
        have hbad' : ∃ l, (Usize.wrapping_add i 1#usize).val ≤ l ∧ l < 26 ∧ (c1.val[l]!).val.length ≠ 1024 := by
          rcases hbad with ⟨l, h1, h2, h3⟩
          have hne_l : l ≠ i.val := by intro heq; subst heq; exact h3 hne
          exact ⟨l, by omega, h2, h3⟩
        unfold host_semantic.noncanonical_inputs_loop0
        exact loop_cont_step _ _ _ _ hbody (ih (Usize.wrapping_add i 1#usize) (by omega) hbad')
      · have hbody : host_semantic.noncanonical_inputs_loop0.body c1 false i =
            ok (.cont (true, Usize.wrapping_add i 1#usize)) := by
          unfold host_semantic.noncanonical_inputs_loop0.body
          simp only [hlt, ↓reduceIte, Bool.false_eq_true, hidx, hnc, lift, bind_ok]
        unfold host_semantic.noncanonical_inputs_loop0
        exact loop_cont_step _ _ _ _ hbody (noncanonical_inputs_loop0_true c1 _)

theorem noncanonical_inputs_false_c1_len
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d g : Array aspis_core.field.QM31 1024#usize)
    (h : host_semantic.noncanonical_inputs c1 d g = ok false) :
    ∀ l < 26, (c1.val[l]!).val.length = 1024 := by
  intro l hl
  by_contra hne
  have hloop0 : host_semantic.noncanonical_inputs_loop0 c1 false 0#usize = ok true :=
    noncanonical_inputs_loop0_bad_len c1 26 0#usize (by simp) ⟨l, by simp, hl, hne⟩
  have htrue : host_semantic.noncanonical_inputs c1 d g = ok true := by
    unfold host_semantic.noncanonical_inputs
    rw [hloop0, bind_ok, noncanonical_inputs_loop1_true, bind_ok, noncanonical_inputs_loop2_true]
  have htf : (ok true : Result Bool) = ok false := htrue.symm.trans h
  rw [Result.ok.injEq] at htf
  cases htf

private theorem lift_column_loop_len
    (v : alloc.vec.Vec aspis_core.field.M31) (hv : v.val.length = 1024)
    (n : Nat) (out : alloc.vec.Vec aspis_core.field.QM31) (j : Usize)
    (hn : j.val + n = 1024) (hlen : out.val.length = j.val) :
    ∃ res, host_semantic.lift_column_loop v out j = ok res ∧ res.val.length = 1024 := by
  induction n generalizing out j with
  | zero =>
    have hge : ¬ (j < alloc.vec.Vec.len v) := by
      intro h; have : j.val < v.val.length := h; omega
    have hbody : host_semantic.lift_column_loop.body v out j = ok (.done out) := by
      unfold host_semantic.lift_column_loop.body
      simp only [hge, ↓reduceIte]
    exact ⟨out, by unfold host_semantic.lift_column_loop; exact loop_done_step _ _ _ hbody, by omega⟩
  | succ n ih =>
    have hlt_nat : j.val < v.val.length := by omega
    have hlt : j < alloc.vec.Vec.len v := hlt_nat
    have hlt_s : j.val < v.slice.val.length := hlt_nat
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v j =
        ok (v.val[j.val]!) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt_nat]
      simp [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice, alloc.vec.Vec.deref,
        Slice.index_usize, List.getElem?_eq_getElem hlt_s]
      rfl
    set q : aspis_core.field.QM31 :=
      { c0 := { a := v.val[j.val]!, b := aspis_core.field.M31.ZERO }, c1 := aspis_core.field.CM31.ZERO }
    have hlift : host_semantic.lift_m31 v.val[j.val]! = ok q := by
      unfold host_semantic.lift_m31 aspis_core.field.CM31.from_m31 aspis_core.field.QM31.from_cm31
      simp only [bind_ok]; rfl
    have hmax_ge : 4294967295 ≤ Usize.max := by
      rcases System.Platform.numBits_eq with h | h <;>
        simp [Usize.max, UScalar.max, Usize.numBits, UScalarTy.numBits, h]
    obtain ⟨out1, hp1, hv1⟩ := vec_push_spec out q (by omega)
    have h1val : (1#usize).val = 1 := rfl
    have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_wrapping_add_val j 1#usize (by omega)
    have hbody : host_semantic.lift_column_loop.body v out j =
        ok (.cont (out1, Usize.wrapping_add j 1#usize)) := by
      unfold host_semantic.lift_column_loop.body
      simp only [hlt, ↓reduceIte, hidx, hlift, hp1, lift, bind_ok]
    have hlen1 : out1.val.length = (Usize.wrapping_add j 1#usize).val := by
      rw [hv1, List.length_append, List.length_singleton, hlen, hj1]
    obtain ⟨res, hres, hres_len⟩ := ih out1 (Usize.wrapping_add j 1#usize) (by omega) hlen1
    exact ⟨res, by unfold host_semantic.lift_column_loop; exact loop_cont_step _ _ _ _ hbody hres, hres_len⟩

theorem lift_column_len
    (v : alloc.vec.Vec aspis_core.field.M31) (hv : v.val.length = 1024) :
    ∃ res, host_semantic.lift_column v = ok res ∧ res.val.length = 1024 := by
  unfold host_semantic.lift_column
  exact lift_column_loop_len v hv 1024 (alloc.vec.Vec.with_capacity aspis_core.field.QM31 (alloc.vec.Vec.len v))
    0#usize (by simp) (by simp [alloc.vec.Vec.with_capacity])

theorem semantic_columns_shape
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (hc1 : ∀ l < 26, (c1.val[l]!).val.length = 1024)
    (h1 g d : Array aspis_core.field.QM31 1024#usize) :
    ∃ cols, host_semantic.semantic_columns c1 h1 g d = ok cols ∧ ColumnShape cols := by
  have hclen : c1.val.length = 26 := by simpa using c1.property
  have hidx : ∀ (k : Usize) (n : Nat), k.val = n → n < 26 → Array.index_usize c1 k = ok (c1.val[n]!) := by
    intro k n hkn hn
    simp [Array.index_usize, Slice.index_usize, hkn, List.getElem?_eq_getElem (show n < c1.val.length by omega)]
  have hlift : ∀ l < 26, ∃ v, host_semantic.lift_column c1.val[l]! = ok v ∧ v.val.length = 1024 :=
    fun l hl => lift_column_len c1.val[l]! (hc1 l hl)
  obtain ⟨v0, hv0, hl0⟩ := hlift 0 (by decide)
  obtain ⟨v1, hv1, hl1⟩ := hlift 1 (by decide)
  obtain ⟨v2, hv2, hl2⟩ := hlift 2 (by decide)
  obtain ⟨v3, hv3, hl3⟩ := hlift 3 (by decide)
  obtain ⟨v4, hv4, hl4⟩ := hlift 4 (by decide)
  obtain ⟨v5, hv5, hl5⟩ := hlift 5 (by decide)
  obtain ⟨v6, hv6, hl6⟩ := hlift 6 (by decide)
  obtain ⟨v7, hv7, hl7⟩ := hlift 7 (by decide)
  obtain ⟨v8, hv8, hl8⟩ := hlift 8 (by decide)
  obtain ⟨v9, hv9, hl9⟩ := hlift 9 (by decide)
  obtain ⟨v10, hv10, hl10⟩ := hlift 10 (by decide)
  obtain ⟨v11, hv11, hl11⟩ := hlift 11 (by decide)
  obtain ⟨v12, hv12, hl12⟩ := hlift 12 (by decide)
  obtain ⟨v13, hv13, hl13⟩ := hlift 13 (by decide)
  obtain ⟨v14, hv14, hl14⟩ := hlift 14 (by decide)
  obtain ⟨v15, hv15, hl15⟩ := hlift 15 (by decide)
  obtain ⟨v16, hv16, hl16⟩ := hlift 16 (by decide)
  obtain ⟨v17, hv17, hl17⟩ := hlift 17 (by decide)
  obtain ⟨v18, hv18, hl18⟩ := hlift 18 (by decide)
  obtain ⟨v19, hv19, hl19⟩ := hlift 19 (by decide)
  obtain ⟨v20, hv20, hl20⟩ := hlift 20 (by decide)
  obtain ⟨v21, hv21, hl21⟩ := hlift 21 (by decide)
  obtain ⟨v22, hv22, hl22⟩ := hlift 22 (by decide)
  obtain ⟨v23, hv23, hl23⟩ := hlift 23 (by decide)
  obtain ⟨v24, hv24, hl24⟩ := hlift 24 (by decide)
  obtain ⟨v25, hv25, hl25⟩ := hlift 25 (by decide)
  obtain ⟨vh1, hvh1, hvalh1⟩ := slice_to_vec_qm31 (Array.to_slice h1)
  obtain ⟨vg, hvg, hvalg⟩ := slice_to_vec_qm31 (Array.to_slice g)
  obtain ⟨vd, hvd, hvald⟩ := slice_to_vec_qm31 (Array.to_slice d)
  have hl26 : vh1.val.length = 1024 := by rw [hvalh1]; simpa [Array.to_slice] using h1.property
  have hl27 : vg.val.length = 1024 := by rw [hvalg]; simpa [Array.to_slice] using g.property
  have hl28 : vd.val.length = 1024 := by rw [hvald]; simpa [Array.to_slice] using d.property
  refine ⟨Array.make 29#usize [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
    v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, vh1, vg, vd], ?_, ?_⟩
  · unfold host_semantic.semantic_columns
    simp only [
      hidx 0#usize 0 rfl (by decide), hidx 1#usize 1 rfl (by decide), hidx 2#usize 2 rfl (by decide),
      hidx 3#usize 3 rfl (by decide), hidx 4#usize 4 rfl (by decide), hidx 5#usize 5 rfl (by decide),
      hidx 6#usize 6 rfl (by decide), hidx 7#usize 7 rfl (by decide), hidx 8#usize 8 rfl (by decide),
      hidx 9#usize 9 rfl (by decide), hidx 10#usize 10 rfl (by decide), hidx 11#usize 11 rfl (by decide),
      hidx 12#usize 12 rfl (by decide), hidx 13#usize 13 rfl (by decide), hidx 14#usize 14 rfl (by decide),
      hidx 15#usize 15 rfl (by decide), hidx 16#usize 16 rfl (by decide), hidx 17#usize 17 rfl (by decide),
      hidx 18#usize 18 rfl (by decide), hidx 19#usize 19 rfl (by decide), hidx 20#usize 20 rfl (by decide),
      hidx 21#usize 21 rfl (by decide), hidx 22#usize 22 rfl (by decide), hidx 23#usize 23 rfl (by decide),
      hidx 24#usize 24 rfl (by decide), hidx 25#usize 25 rfl (by decide),
      hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14,
      hv15, hv16, hv17, hv18, hv19, hv20, hv21, hv22, hv23, hv24, hv25,
      hvh1, hvg, hvd, lift, bind_ok]
  · intro lane hlane
    have hval_arr : (Array.make 29#usize [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
        v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, vh1, vg, vd]).val =
        [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
         v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, vh1, vg, vd] := by
      simp [Array.make]
    rw [hval_arr]
    match lane with
    | 0 => exact hl0 | 1 => exact hl1 | 2 => exact hl2 | 3 => exact hl3 | 4 => exact hl4
    | 5 => exact hl5 | 6 => exact hl6 | 7 => exact hl7 | 8 => exact hl8 | 9 => exact hl9
    | 10 => exact hl10 | 11 => exact hl11 | 12 => exact hl12 | 13 => exact hl13 | 14 => exact hl14
    | 15 => exact hl15 | 16 => exact hl16 | 17 => exact hl17 | 18 => exact hl18 | 19 => exact hl19
    | 20 => exact hl20 | 21 => exact hl21 | 22 => exact hl22 | 23 => exact hl23 | 24 => exact hl24
    | 25 => exact hl25 | 26 => exact hl26 | 27 => exact hl27 | 28 => exact hl28
    | n + 29 => omega

/-- Caller-side `ColumnShape` discharge for `host_semantic.build_with_helper_mode` (the sole
    production caller of `host_sumcheck.prove_sumcheck_folded`): on the `!noncanonical_inputs`
    branch, for any `h1 : Array QM31 1024#usize` (obtained via `try_into`), `semantic_columns`
    produces 29 columns satisfying `ColumnShape`. -/
theorem caller_semantic_columns_shape
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h1 g d : Array aspis_core.field.QM31 1024#usize)
    (hcanon : host_semantic.noncanonical_inputs c1 d g = ok false) :
    ∃ cols, host_semantic.semantic_columns c1 h1 g d = ok cols ∧ ColumnShape cols :=
  semantic_columns_shape c1 (noncanonical_inputs_false_c1_len c1 d g hcanon) h1 g d

#print axioms noncanonical_inputs_false_c1_len
#print axioms lift_column_len
#print axioms semantic_columns_shape
#print axioms caller_semantic_columns_shape

end Pin3Fold
