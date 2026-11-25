import ColumnShape36g
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

theorem noncanonical_loop0_canon36 (platform : I1.PlatformWord64) (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (b : Bool) (hb : host_semantic.noncanonical_inputs_loop0 c1 false 0#usize = ok b) :
    b = false → ∀ i, i < 26 → (c1[i]!).val.length = 1024 ∧ ∀ y ∈ (c1[i]!).val, CanonM31 y := by
  unfold host_semantic.noncanonical_inputs_loop0 at hb
  have key := I1.loop_return_invariant
    (fun (s : Bool × Usize) => host_semantic.noncanonical_inputs_loop0.body c1 s.1 s.2)
    (fun s => s.2.val ≤ 26 ∧ (s.1 = false → ∀ j, j < s.2.val → (c1[j]!).val.length = 1024 ∧ ∀ y ∈ (c1[j]!).val, CanonM31 y))
    (fun y => y = false → ∀ i, i < 26 → (c1[i]!).val.length = 1024 ∧ ∀ y ∈ (c1[i]!).val, CanonM31 y) ?_ (false, 0#usize) ⟨by simp, by simp⟩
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
        show ((i1.val ≤ 26) ∧ (rej1 = false → ∀ j, j < i1.val → (c1[j]!).val.length = 1024 ∧ ∀ y ∈ (c1[j]!).val, CanonM31 y))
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
        have hl := noncanonical_column_canon36 platform v hnb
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


/-- A successful `noncanonical_inputs` returning `false`: the 26 base columns have length 1024 and canonical entries, and
`d` and `g` have canonical entries (the QM31 round trip of `qm31_noncanonical`). -/
theorem noncanonical_inputs_canon36 (platform : I1.PlatformWord64) (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d g : Array aspis_core.field.QM31 1024#usize) (h : host_semantic.noncanonical_inputs c1 d g = ok false) :
    (∀ i, i < 26 → (c1[i]!).val.length = 1024 ∧ ∀ y ∈ (c1[i]!).val, CanonM31 y) ∧
    (∀ q ∈ d.val, CanonQM31 q) ∧ (∀ q ∈ g.val, CanonQM31 q) := by
  unfold host_semantic.noncanonical_inputs at h
  obtain ⟨r0, h0, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r1, h1, h⟩ := I1.bind_returns _ _ _ h
  have e2 := noncanonical_loop2_canon36 platform g r1 false h rfl
  have e1 := noncanonical_loop1_canon36 platform d r0 r1 h1 e2.1
  exact ⟨noncanonical_loop0_canon36 platform c1 r0 h0 e1.1, e1.2, e2.2⟩

#print axioms noncanonical_loop0_canon36
#print axioms noncanonical_inputs_canon36
end I3
