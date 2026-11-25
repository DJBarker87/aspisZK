import CompilerRowWire27a
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- A returning `noncanonical_column` result of `false` forces the column length `1024`. -/
theorem noncanonical_column_len27 (v : alloc.vec.Vec aspis_core.field.M31)
    (h : host_semantic.noncanonical_column v = ok false) : v.val.length = 1024 := by
  unfold host_semantic.noncanonical_column at h
  by_cases hl : alloc.vec.Vec.len v != 1024#usize
  · simp [hl] at h
  · have : (alloc.vec.Vec.len v).val = 1024 := by
      simp only [bne_iff_ne, ne_eq, not_not] at hl
      rw [hl]; rfl
    simpa [alloc.vec.Vec.len] using this

/-- Loop 0 of `noncanonical_inputs`: a final `false` means the flag was false on entry and the first `26` columns have
length 1024 (those at or above the entry index; all of them from index 0). -/
theorem noncanonical_loop0_27 (platform : I1.PlatformWord64) (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (b : Bool) (hb : host_semantic.noncanonical_inputs_loop0 c1 false 0#usize = ok b) :
    b = false → ∀ i, i < 26 → (c1[i]!).val.length = 1024 := by
  unfold host_semantic.noncanonical_inputs_loop0 at hb
  have key := I1.loop_return_invariant
    (fun (s : Bool × Usize) => host_semantic.noncanonical_inputs_loop0.body c1 s.1 s.2)
    (fun s => s.2.val ≤ 26 ∧ (s.1 = false → ∀ j, j < s.2.val → (c1[j]!).val.length = 1024))
    (fun y => y = false → ∀ i, i < 26 → (c1[i]!).val.length = 1024) ?_ (false, 0#usize) ⟨by simp, by simp⟩
  · exact key b hb
  · rintro ⟨rej, i⟩ ⟨hi, hinv⟩ r hr
    dsimp only at hi hinv hr
    unfold host_semantic.noncanonical_inputs_loop0.body at hr
    by_cases hlt : i < 26#usize
    · rw [if_pos hlt] at hr
      by_cases hrej : rej = true
      · subst hrej
        simp only [if_true] at hr
        have := Result.ok_injective hr
        subst this
        intro h; simp at h
      · simp only [hrej, if_false, Bool.false_eq_true] at hr
        obtain ⟨v, hv, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨nb, hnb, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨rej1, hrej1, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨i1, hi1, hr⟩ := I1.bind_returns _ _ _ hr
        have e := Result.ok_injective hr
        subst e
        have hi26 : i.val < 26 := by simpa using hlt
        have hi1v : i1.val = i.val + 1 := by
          have : i1 = Usize.wrapping_add i 1#usize := (Result.ok_injective hi1).symm
          subst this
          exact I2.wrap_add_small platform i 1#usize (by simp; omega)
        have hrej_f : rej = false := by simpa using hrej
        subst hrej_f
        show ((i1.val ≤ 26) ∧ (rej1 = false → ∀ j, j < i1.val → (c1[j]!).val.length = 1024))
        refine ⟨by omega, ?_⟩
        intro hr1
        have hnb' : nb = false := by
          by_contra hne
          have : nb = true := by simpa using hne
          subst this
          simp only [if_true] at hrej1
          have := Result.ok_injective hrej1
          rw [← this] at hr1; simp at hr1
        subst hnb'
        simp only [Bool.false_eq_true, if_false] at hrej1
        have hv' : v = c1[i.val]! := I2.index_read c1 i v hv
        have hl := noncanonical_column_len27 v hnb
        rw [hi1v]
        intro j hj
        by_cases hji : j < i.val
        · exact hinv rfl j hji
        · have : j = i.val := by omega
          subst this
          rw [← hv']; exact hl
    · rw [if_neg hlt] at hr
      have e := Result.ok_injective hr
      subst e
      intro hy j hj
      have : i.val = 26 := by
        have : ¬ i.val < 26 := by simpa using hlt
        omega
      exact hinv hy j (by omega)

#print axioms noncanonical_column_len27
#print axioms noncanonical_loop0_27
end I3
