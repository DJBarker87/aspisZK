import ColumnShape36m
import CompilerRowCarryBits30
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

theorem array_index_total36 {α : Type} {n : Usize} [Inhabited α] (a : Array α n) (i : Usize)
    (hi : i.val < a.val.length) : Array.index_usize a i = ok a.val[i.val]! := by
  unfold Array.index_usize
  have : a.val[i.val]? = some a.val[i.val] := List.getElem?_eq_getElem hi
  simp [Array.getElem?_Usize_eq, this, getElem!_pos a.val i.val hi]

theorem vec_index_total36 {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val]! := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  have : v.val[i.val]? = some v.val[i.val] := List.getElem?_eq_getElem hi
  simp [Slice.getElem?_Usize_eq, this, getElem!_pos v.val i.val hi]

/-- Converse of the `d` / `g` loops (`noncanonical_inputs_loop1` / `loop2` share this shape through the two lemmas below). -/
theorem noncanonical_loop1_of_canon36 (platform : I1.PlatformWord64) (d : Array aspis_core.field.QM31 1024#usize)
    (hd : ∀ q ∈ d.val, CanonQM31 q) :
    host_semantic.noncanonical_inputs_loop1 d false 0#usize = ok false := by
  unfold host_semantic.noncanonical_inputs_loop1
  have hstep : ∀ x : Bool × Usize, (x.1 = false ∧ x.2.val ≤ 1024) →
      ∃ r, host_semantic.noncanonical_inputs_loop1.body d x.1 x.2 = ok r ∧
        match r with
        | .cont y => (y.1 = false ∧ y.2.val ≤ 1024) ∧ 1024 - y.2.val < 1024 - x.2.val
        | .done z => z = false := by
    rintro ⟨r, j⟩ ⟨hr, hj⟩
    dsimp only at hr hj
    subst hr
    unfold host_semantic.noncanonical_inputs_loop1.body
    by_cases hlt : j < 1024#usize
    · rw [if_pos hlt]
      have hjl : j.val < 1024 := by simpa using hlt
      have hdl : d.val.length = 1024 := d.property
      have hq : d.val[j.val]! ∈ d.val := by
        rw [getElem!_pos d.val j.val (by omega)]; exact List.getElem_mem _
      simp only [Bool.false_eq_true, if_false]
      rw [array_index_total36 d j (by omega)]
      simp only [bind_ok]
      rw [qm31_noncanonical_of_canon36 _ (hd _ hq)]
      simp only [bind_ok, Bool.false_eq_true, if_false, lift]
      have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 := I2.wrap_add_small platform j 1#usize (by simp; omega)
      refine ⟨_, rfl, ?_⟩
      show (false = false ∧ (Usize.wrapping_add j 1#usize).val ≤ 1024) ∧ 1024 - (Usize.wrapping_add j 1#usize).val < 1024 - j.val
      exact ⟨⟨rfl, by omega⟩, by omega⟩
    · rw [if_neg hlt]
      exact ⟨_, rfl, rfl⟩
  obtain ⟨y, hy, hp⟩ := I2.loop_ok_inv30
    (fun (s : Bool × Usize) => host_semantic.noncanonical_inputs_loop1.body d s.1 s.2)
    (fun s => 1024 - s.2.val) (fun s => s.1 = false ∧ s.2.val ≤ 1024) (fun y => y = false) (false, 0#usize)
    ⟨rfl, by simp⟩ (by intro x hx; obtain ⟨r, hr, hp⟩ := hstep x hx; exact ⟨r, hr, by cases r <;> simpa using hp⟩)
  rw [hy, hp]

end I3
