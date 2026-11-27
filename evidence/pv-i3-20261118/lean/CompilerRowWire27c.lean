import CompilerRowWire27b
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Loop 1 of `noncanonical_inputs`: a final `false` means the flag was false on entry. -/
theorem noncanonical_loop1_27 (d : Array aspis_core.field.QM31 1024#usize) (rej : Bool) (j : Usize) (b : Bool)
    (hb : host_semantic.noncanonical_inputs_loop1 d rej j = ok b) : b = false → rej = false := by
  unfold host_semantic.noncanonical_inputs_loop1 at hb
  have key := I1.loop_return_invariant
    (fun (s : Bool × Usize) => host_semantic.noncanonical_inputs_loop1.body d s.1 s.2)
    (fun s => s.1 = false → rej = false) (fun y => y = false → rej = false) ?_ (rej, j) (fun h => h)
  · exact key b hb
  · rintro ⟨r', j'⟩ hinv x hx
    dsimp only at hinv hx
    unfold host_semantic.noncanonical_inputs_loop1.body at hx
    by_cases hlt : j' < 1024#usize
    · rw [if_pos hlt] at hx
      by_cases hr : r' = true
      · subst hr
        simp only [if_true] at hx
        have := Result.ok_injective hx
        subst this
        exact hinv
      · simp only [hr, if_false, Bool.false_eq_true] at hx
        obtain ⟨q, hq, hx⟩ := I1.bind_returns _ _ _ hx
        obtain ⟨nb, hnb, hx⟩ := I1.bind_returns _ _ _ hx
        obtain ⟨r1, hr1, hx⟩ := I1.bind_returns _ _ _ hx
        obtain ⟨j1, hj1, hx⟩ := I1.bind_returns _ _ _ hx
        have e := Result.ok_injective hx
        subst e
        show r1 = false → rej = false
        intro h1
        have hr' : r' = false := by simpa using hr
        apply hinv hr'
      
    · rw [if_neg hlt] at hx
      have e := Result.ok_injective hx
      subst e
      exact hinv

theorem noncanonical_loop2_27 (d : Array aspis_core.field.QM31 1024#usize) (rej : Bool) (j : Usize) (b : Bool)
    (hb : host_semantic.noncanonical_inputs_loop2 d rej j = ok b) : b = false → rej = false := by
  unfold host_semantic.noncanonical_inputs_loop2 at hb
  have key := I1.loop_return_invariant
    (fun (s : Bool × Usize) => host_semantic.noncanonical_inputs_loop2.body d s.1 s.2)
    (fun s => s.1 = false → rej = false) (fun y => y = false → rej = false) ?_ (rej, j) (fun h => h)
  · exact key b hb
  · rintro ⟨r', j'⟩ hinv x hx
    dsimp only at hinv hx
    unfold host_semantic.noncanonical_inputs_loop2.body at hx
    by_cases hlt : j' < 1024#usize
    · rw [if_pos hlt] at hx
      by_cases hr : r' = true
      · subst hr
        simp only [if_true] at hx
        have := Result.ok_injective hx
        subst this
        exact hinv
      · simp only [hr, if_false, Bool.false_eq_true] at hx
        obtain ⟨q, hq, hx⟩ := I1.bind_returns _ _ _ hx
        obtain ⟨nb, hnb, hx⟩ := I1.bind_returns _ _ _ hx
        obtain ⟨r1, hr1, hx⟩ := I1.bind_returns _ _ _ hx
        obtain ⟨j1, hj1, hx⟩ := I1.bind_returns _ _ _ hx
        have e := Result.ok_injective hx
        subst e
        show r1 = false → rej = false
        intro h1
        have hr' : r' = false := by simpa using hr
        apply hinv hr'
      
    · rw [if_neg hlt] at hx
      have e := Result.ok_injective hx
      subst e
      exact hinv

/-- A successful `noncanonical_inputs` returning `false` gives every one of the 26 columns length 1024. -/
theorem noncanonical_inputs_len27 (platform : I1.PlatformWord64) (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d g : Array aspis_core.field.QM31 1024#usize) (h : host_semantic.noncanonical_inputs c1 d g = ok false) :
    ∀ i, i < 26 → (c1[i]!).val.length = 1024 := by
  unfold host_semantic.noncanonical_inputs at h
  obtain ⟨r0, h0, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r1, h1, h⟩ := I1.bind_returns _ _ _ h
  have e1 := noncanonical_loop2_27 g r1 0#usize false h rfl
  have e2 := noncanonical_loop1_27 d r0 0#usize r1 h1
  have e3 := e2 e1
  exact noncanonical_loop0_27 platform c1 r0 h0 e3

#print axioms noncanonical_loop1_27
#print axioms noncanonical_loop2_27
#print axioms noncanonical_inputs_len27
end I3
