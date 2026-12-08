import R2LExitsPostOracle
import PlatformWord

noncomputable section
namespace PTOP.R2L.Exits
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false

def M31Canon (m : aspis_core.field.M31) : Prop :=
  m.val < aspis_core.field.P.val

def CM31Canon (c : aspis_core.field.CM31) : Prop :=
  M31Canon c.a ∧ M31Canon c.b

def QM31Canon (q : aspis_core.field.QM31) : Prop :=
  CM31Canon q.c0 ∧ CM31Canon q.c1

theorem usize_add_one_eq (_platform : I1.PlatformWord64) (i : Usize) (hi : i.val < 1024) :
    (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
  PlatformWord.usize_wrapping_add_one i (by omega)

theorem noncanonical_column_loop_false (platform : I1.PlatformWord64)
    (v : alloc.vec.Vec aspis_core.field.M31) (hlen : v.val.length = 1024)
    (hcanon : ∀ k (hk : k < 1024), M31Canon (v.val[k]'(by omega))) :
    ∀ n (j : Usize), j.val + n = 1024 →
      host_semantic.noncanonical_column_loop v false j = ok false := by
  intro n
  induction n with
  | zero =>
    intro j hj
    have hbody : host_semantic.noncanonical_column_loop.body v false j = ok (ControlFlow.done false) := by
      unfold host_semantic.noncanonical_column_loop.body
      have hnotlt : ¬ (j < alloc.vec.Vec.len v) := by
        change ¬ j.val < v.val.length
        omega
      simp [hnotlt]
    unfold host_semantic.noncanonical_column_loop
    rw [loop]
    simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
  | succ m ih =>
    intro j hj
    have hbody : host_semantic.noncanonical_column_loop.body v false j =
        ok (ControlFlow.cont (false, Std.Usize.wrapping_add j 1#usize)) := by
      unfold host_semantic.noncanonical_column_loop.body
      have hlt : j < alloc.vec.Vec.len v := by
        change j.val < v.val.length
        omega
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v j =
          ok (v.val[j.val]'(by omega)) := by
        unfold alloc.vec.Vec.index
        dsimp only [core.slice.index.SliceIndexUsizeSlice]
        unfold core.slice.index.Usize.index Slice.index_usize
        have hv : v.slice.val = v.val := by cases v; rfl
        have e : v.slice[j]? = some (v.val[j.val]'(by omega)) := by
          rw [Slice.getElem?_Usize_eq, hv]
          exact List.getElem?_eq_getElem (by omega)
        rw [e]
      have hnotge : ¬ (v.val[j.val]'(by omega) ≥ aspis_core.field.P) := by
        have hc := hcanon j.val (by omega)
        unfold M31Canon at hc
        change ¬ aspis_core.field.P.val ≤ (v.val[j.val]'(by omega)).val
        omega
      simp only [hlt, ↓reduceIte, Bool.false_eq_true, hidx, bind_tc_eq, bind_ok, lift, hnotge]
    have hstep : (Std.Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_add_one_eq platform j (by omega)
    unfold host_semantic.noncanonical_column_loop
    rw [loop]
    simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
    exact ih (Std.Usize.wrapping_add j 1#usize) (by omega)

theorem noncanonical_column_false_of_canonical (platform : I1.PlatformWord64)
    (v : alloc.vec.Vec aspis_core.field.M31) (hlen : v.val.length = 1024)
    (hcanon : ∀ k (hk : k < 1024), M31Canon (v.val[k]'(by omega))) :
    host_semantic.noncanonical_column v = ok false := by
  unfold host_semantic.noncanonical_column
  have hne : ¬ (alloc.vec.Vec.len v != 1024#usize) := by
    simp only [bne_iff_ne, ne_eq, not_not]
    apply UScalar.eq_of_val_eq
    simpa [alloc.vec.Vec.len] using hlen
  simp only [hne, ↓reduceIte]
  exact noncanonical_column_loop_false platform v hlen hcanon 1024 0#usize (by rfl)

theorem noncanonical_inputs_loop0_false (platform : I1.PlatformWord64)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (hcols : ∀ k (hk : k < 26),
      host_semantic.noncanonical_column (c1.val[k]'(by rw [c1.property]; exact hk)) = ok false) :
    ∀ n (i : Usize), i.val + n = 26 →
      host_semantic.noncanonical_inputs_loop0 c1 false i = ok false := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have hbody : host_semantic.noncanonical_inputs_loop0.body c1 false i =
        ok (ControlFlow.done false) := by
      unfold host_semantic.noncanonical_inputs_loop0.body
      have hnotlt : ¬ (i < 26#usize) := by change ¬ i.val < 26; omega
      simp [hnotlt]
    unfold host_semantic.noncanonical_inputs_loop0
    rw [loop]
    simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
  | succ m ih =>
    intro i hi
    have hbody : host_semantic.noncanonical_inputs_loop0.body c1 false i =
        ok (ControlFlow.cont (false, Std.Usize.wrapping_add i 1#usize)) := by
      unfold host_semantic.noncanonical_inputs_loop0.body
      have hlt : i < 26#usize := by change i.val < 26; omega
      have hidx : Array.index_usize c1 i = ok (c1.val[i.val]'(by rw [c1.property]; omega)) := by
        simp [Array.index_usize, List.getElem?_eq_getElem (by rw [c1.property]; omega)]
      have hcol := hcols i.val (by omega)
      simp only [hlt, ↓reduceIte, Bool.false_eq_true, hidx, hcol, bind_tc_eq, bind_ok, lift]
    have hstep : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_add_one_eq platform i (by omega)
    unfold host_semantic.noncanonical_inputs_loop0
    rw [loop]
    simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
    exact ih (Std.Usize.wrapping_add i 1#usize) (by omega)

theorem noncanonical_inputs_loop1_false (platform : I1.PlatformWord64)
    (d : Array aspis_core.field.QM31 1024#usize)
    (hds : ∀ k (hk : k < 1024),
      host_semantic.qm31_noncanonical (d.val[k]'(by rw [d.property]; exact hk)) = ok false) :
    ∀ n (j : Usize), j.val + n = 1024 →
      host_semantic.noncanonical_inputs_loop1 d false j = ok false := by
  intro n
  induction n with
  | zero =>
    intro j hj
    have hbody : host_semantic.noncanonical_inputs_loop1.body d false j =
        ok (ControlFlow.done false) := by
      unfold host_semantic.noncanonical_inputs_loop1.body
      have hnotlt : ¬ (j < 1024#usize) := by change ¬ j.val < 1024; omega
      simp [hnotlt]
    unfold host_semantic.noncanonical_inputs_loop1
    rw [loop]
    simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
  | succ m ih =>
    intro j hj
    have hbody : host_semantic.noncanonical_inputs_loop1.body d false j =
        ok (ControlFlow.cont (false, Std.Usize.wrapping_add j 1#usize)) := by
      unfold host_semantic.noncanonical_inputs_loop1.body
      have hlt : j < 1024#usize := by change j.val < 1024; omega
      have hidx : Array.index_usize d j = ok (d.val[j.val]'(by rw [d.property]; omega)) := by
        simp [Array.index_usize, List.getElem?_eq_getElem (by rw [d.property]; omega)]
      have hd := hds j.val (by omega)
      simp only [hlt, ↓reduceIte, Bool.false_eq_true, hidx, hd, bind_tc_eq, bind_ok, lift]
    have hstep : (Std.Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_add_one_eq platform j (by omega)
    unfold host_semantic.noncanonical_inputs_loop1
    rw [loop]
    simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
    exact ih (Std.Usize.wrapping_add j 1#usize) (by omega)

theorem noncanonical_inputs_loop2_false (platform : I1.PlatformWord64)
    (g : Array aspis_core.field.QM31 1024#usize)
    (hgs : ∀ k (hk : k < 1024),
      host_semantic.qm31_noncanonical (g.val[k]'(by rw [g.property]; exact hk)) = ok false) :
    ∀ n (j : Usize), j.val + n = 1024 →
      host_semantic.noncanonical_inputs_loop2 g false j = ok false := by
  intro n
  induction n with
  | zero =>
    intro j hj
    have hbody : host_semantic.noncanonical_inputs_loop2.body g false j =
        ok (ControlFlow.done false) := by
      unfold host_semantic.noncanonical_inputs_loop2.body
      have hnotlt : ¬ (j < 1024#usize) := by change ¬ j.val < 1024; omega
      simp [hnotlt]
    unfold host_semantic.noncanonical_inputs_loop2
    rw [loop]
    simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
  | succ m ih =>
    intro j hj
    have hbody : host_semantic.noncanonical_inputs_loop2.body g false j =
        ok (ControlFlow.cont (false, Std.Usize.wrapping_add j 1#usize)) := by
      unfold host_semantic.noncanonical_inputs_loop2.body
      have hlt : j < 1024#usize := by change j.val < 1024; omega
      have hidx : Array.index_usize g j = ok (g.val[j.val]'(by rw [g.property]; omega)) := by
        simp [Array.index_usize, List.getElem?_eq_getElem (by rw [g.property]; omega)]
      have hg := hgs j.val (by omega)
      simp only [hlt, ↓reduceIte, Bool.false_eq_true, hidx, hg, bind_tc_eq, bind_ok, lift]
    have hstep : (Std.Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_add_one_eq platform j (by omega)
    unfold host_semantic.noncanonical_inputs_loop2
    rw [loop]
    simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
    exact ih (Std.Usize.wrapping_add j 1#usize) (by omega)

/-- Exit 2 (`host_semantic.noncanonical_inputs`) NEVER fires when every `c1` column has length
1024 with canonical `M31` entries (`< P`) and every `d`, `g` entry passes `qm31_noncanonical`. -/
theorem noncanonical_inputs_false_of_canonical (platform : I1.PlatformWord64)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d g : Array aspis_core.field.QM31 1024#usize)
    (hc1_len : ∀ k (hk : k < 26), (c1.val[k]'(by rw [c1.property]; exact hk)).val.length = 1024)
    (hc1_canon : ∀ k (hk : k < 26) r (hr : r < 1024),
      M31Canon ((c1.val[k]'(by rw [c1.property]; exact hk)).val[r]'(by rw [hc1_len k hk]; exact hr)))
    (hd : ∀ r (hr : r < 1024),
      host_semantic.qm31_noncanonical (d.val[r]'(by rw [d.property]; exact hr)) = ok false)
    (hg : ∀ r (hr : r < 1024),
      host_semantic.qm31_noncanonical (g.val[r]'(by rw [g.property]; exact hr)) = ok false) :
    host_semantic.noncanonical_inputs c1 d g = ok false := by
  unfold host_semantic.noncanonical_inputs
  have h0 : host_semantic.noncanonical_inputs_loop0 c1 false 0#usize = ok false := by
    apply noncanonical_inputs_loop0_false platform c1 _ 26 0#usize (by rfl)
    intro k hk
    exact noncanonical_column_false_of_canonical platform _ (hc1_len k hk) (hc1_canon k hk)
  have h1 : host_semantic.noncanonical_inputs_loop1 d false 0#usize = ok false :=
    noncanonical_inputs_loop1_false platform d hd 1024 0#usize (by rfl)
  have h2 : host_semantic.noncanonical_inputs_loop2 g false 0#usize = ok false :=
    noncanonical_inputs_loop2_false platform g hg 1024 0#usize (by rfl)
  simp only [h0, h1, h2, bind_ok]

#print axioms noncanonical_column_false_of_canonical
#print axioms noncanonical_inputs_false_of_canonical
end PTOP.R2L.Exits
end
