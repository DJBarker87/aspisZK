import ColumnShape36n
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

/-- Converse of the `d` / `g` loops (`noncanonical_inputs_loop2` / `loop2` share this shape through the two lemmas below). -/
theorem noncanonical_loop2_of_canon36 (platform : I1.PlatformWord64) (d : Array aspis_core.field.QM31 1024#usize)
    (hd : ∀ q ∈ d.val, CanonQM31 q) :
    host_semantic.noncanonical_inputs_loop2 d false 0#usize = ok false := by
  unfold host_semantic.noncanonical_inputs_loop2
  have hstep : ∀ x : Bool × Usize, (x.1 = false ∧ x.2.val ≤ 1024) →
      ∃ r, host_semantic.noncanonical_inputs_loop2.body d x.1 x.2 = ok r ∧
        match r with
        | .cont y => (y.1 = false ∧ y.2.val ≤ 1024) ∧ 1024 - y.2.val < 1024 - x.2.val
        | .done z => z = false := by
    rintro ⟨r, j⟩ ⟨hr, hj⟩
    dsimp only at hr hj
    subst hr
    unfold host_semantic.noncanonical_inputs_loop2.body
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
    (fun (s : Bool × Usize) => host_semantic.noncanonical_inputs_loop2.body d s.1 s.2)
    (fun s => 1024 - s.2.val) (fun s => s.1 = false ∧ s.2.val ≤ 1024) (fun y => y = false) (false, 0#usize)
    ⟨rfl, by simp⟩ (by intro x hx; obtain ⟨r, hr, hp⟩ := hstep x hx; exact ⟨r, hr, by cases r <;> simpa using hp⟩)
  rw [hy, hp]


theorem noncanonical_column_loop_of_canon36 (platform : I1.PlatformWord64) (v : alloc.vec.Vec aspis_core.field.M31)
    (hlen : v.val.length = 1024) (hv : ∀ y ∈ v.val, CanonM31 y) :
    host_semantic.noncanonical_column_loop v false 0#usize = ok false := by
  unfold host_semantic.noncanonical_column_loop
  have hstep : ∀ x : Bool × Usize, (x.1 = false ∧ x.2.val ≤ 1024) →
      ∃ r, host_semantic.noncanonical_column_loop.body v x.1 x.2 = ok r ∧
        match r with
        | .cont y => (y.1 = false ∧ y.2.val ≤ 1024) ∧ 1024 - y.2.val < 1024 - x.2.val
        | .done z => z = false := by
    rintro ⟨r, j⟩ ⟨hr, hj⟩
    dsimp only at hr hj
    subst hr
    unfold host_semantic.noncanonical_column_loop.body
    by_cases hlt : j < alloc.vec.Vec.len v
    · rw [if_pos hlt]
      have hjl : j.val < v.val.length := by
        have : j.val < (alloc.vec.Vec.len v).val := hlt
        simpa [alloc.vec.Vec.len] using this
      have hq : v.val[j.val]! ∈ v.val := by
        rw [getElem!_pos v.val j.val hjl]; exact List.getElem_mem _
      simp only [Bool.false_eq_true, if_false]
      rw [vec_index_total36 v j hjl]
      simp only [bind_ok]
      have hnp : ¬ v.val[j.val]! ≥ aspis_core.field.P := not_ge_of_canon36 _ (hv _ hq)
      rw [if_neg hnp]
      simp only [bind_ok, lift]
      have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 := I2.wrap_add_small platform j 1#usize (by simp; omega)
      refine ⟨_, rfl, ?_⟩
      show (false = false ∧ (Usize.wrapping_add j 1#usize).val ≤ 1024) ∧ 1024 - (Usize.wrapping_add j 1#usize).val < 1024 - j.val
      exact ⟨⟨rfl, by omega⟩, by omega⟩
    · rw [if_neg hlt]
      exact ⟨_, rfl, rfl⟩
  obtain ⟨y, hy, hp⟩ := I2.loop_ok_inv30
    (fun (s : Bool × Usize) => host_semantic.noncanonical_column_loop.body v s.1 s.2)
    (fun s => 1024 - s.2.val) (fun s => s.1 = false ∧ s.2.val ≤ 1024) (fun y => y = false) (false, 0#usize)
    ⟨rfl, by simp⟩ (by intro x hx; obtain ⟨r, hr, hp⟩ := hstep x hx; exact ⟨r, hr, by cases r <;> simpa using hp⟩)
  rw [hy, hp]

theorem noncanonical_column_of_canon36 (platform : I1.PlatformWord64) (v : alloc.vec.Vec aspis_core.field.M31)
    (hlen : v.val.length = 1024) (hv : ∀ y ∈ v.val, CanonM31 y) :
    host_semantic.noncanonical_column v = ok false := by
  unfold host_semantic.noncanonical_column
  have : alloc.vec.Vec.len v = 1024#usize := by
    apply UScalar.eq_of_val_eq
    simpa [alloc.vec.Vec.len] using hlen
  rw [this]
  simp only [ne_eq, not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, if_false]
  exact noncanonical_column_loop_of_canon36 platform v hlen hv

theorem noncanonical_loop0_of_canon36 (platform : I1.PlatformWord64) (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (hc : ∀ i, i < 26 → (c1[i]!).val.length = 1024 ∧ ∀ y ∈ (c1[i]!).val, CanonM31 y) :
    host_semantic.noncanonical_inputs_loop0 c1 false 0#usize = ok false := by
  unfold host_semantic.noncanonical_inputs_loop0
  have hstep : ∀ x : Bool × Usize, (x.1 = false ∧ x.2.val ≤ 26) →
      ∃ r, host_semantic.noncanonical_inputs_loop0.body c1 x.1 x.2 = ok r ∧
        match r with
        | .cont y => (y.1 = false ∧ y.2.val ≤ 26) ∧ 26 - y.2.val < 26 - x.2.val
        | .done z => z = false := by
    rintro ⟨r, j⟩ ⟨hr, hj⟩
    dsimp only at hr hj
    subst hr
    unfold host_semantic.noncanonical_inputs_loop0.body
    by_cases hlt : j < 26#usize
    · rw [if_pos hlt]
      have hjl : j.val < 26 := by simpa using hlt
      have hcl : c1.val.length = 26 := c1.property
      simp only [Bool.false_eq_true, if_false]
      rw [array_index_total36 c1 j (by omega)]
      simp only [bind_ok]
      have hcj : (c1.val[j.val]!).val.length = 1024 ∧ ∀ y ∈ (c1.val[j.val]!).val, CanonM31 y := by
        have := hc j.val hjl
        rwa [Array.getElem!_Nat_eq] at this
      rw [noncanonical_column_of_canon36 platform _ hcj.1 hcj.2]
      simp only [bind_ok, Bool.false_eq_true, if_false, lift]
      have hj1 : (Usize.wrapping_add j 1#usize).val = j.val + 1 := I2.wrap_add_small platform j 1#usize (by simp; omega)
      refine ⟨_, rfl, ?_⟩
      show (false = false ∧ (Usize.wrapping_add j 1#usize).val ≤ 26) ∧ 26 - (Usize.wrapping_add j 1#usize).val < 26 - j.val
      exact ⟨⟨rfl, by omega⟩, by omega⟩
    · rw [if_neg hlt]
      exact ⟨_, rfl, rfl⟩
  obtain ⟨y, hy, hp⟩ := I2.loop_ok_inv30
    (fun (s : Bool × Usize) => host_semantic.noncanonical_inputs_loop0.body c1 s.1 s.2)
    (fun s => 26 - s.2.val) (fun s => s.1 = false ∧ s.2.val ≤ 26) (fun y => y = false) (false, 0#usize)
    ⟨rfl, by simp⟩ (by intro x hx; obtain ⟨r, hr, hp⟩ := hstep x hx; exact ⟨r, hr, by cases r <;> simpa using hp⟩)
  rw [hy, hp]

/-- Converse of `noncanonical_inputs_canon36`: canonical `c1` columns (length 1024), `d` and `g` make the emitted
`noncanonical_inputs` return `false`, i.e. the `Err Public` of the helper-public site does not fire for them. -/
theorem noncanonical_inputs_of_canon36 (platform : I1.PlatformWord64) (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d g : Array aspis_core.field.QM31 1024#usize)
    (hc : ∀ i, i < 26 → (c1[i]!).val.length = 1024 ∧ ∀ y ∈ (c1[i]!).val, CanonM31 y)
    (hd : ∀ q ∈ d.val, CanonQM31 q) (hg : ∀ q ∈ g.val, CanonQM31 q) :
    host_semantic.noncanonical_inputs c1 d g = ok false := by
  unfold host_semantic.noncanonical_inputs
  rw [noncanonical_loop0_of_canon36 platform c1 hc]
  simp only [bind_ok]
  rw [noncanonical_loop1_of_canon36 platform d hd]
  simp only [bind_ok]
  exact noncanonical_loop2_of_canon36 platform g hg

#print axioms noncanonical_inputs_of_canon36
end I3
