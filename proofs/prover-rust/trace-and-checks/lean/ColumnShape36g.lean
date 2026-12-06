import ColumnShape36f
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

theorem noncanonical_loop1_canon36 (platform : I1.PlatformWord64) (d : Array aspis_core.field.QM31 1024#usize)
    (rej : Bool) (b : Bool) (hb : host_semantic.noncanonical_inputs_loop1 d rej 0#usize = ok b) :
    b = false → rej = false ∧ ∀ q ∈ d.val, CanonQM31 q := by
  unfold host_semantic.noncanonical_inputs_loop1 at hb
  have key := I1.loop_return_invariant
    (fun (s : Bool × Usize) => host_semantic.noncanonical_inputs_loop1.body d s.1 s.2)
    (fun s => s.2.val ≤ 1024 ∧ (s.1 = false → rej = false ∧ ∀ k, k < s.2.val → CanonQM31 d[k]!))
    (fun y => y = false → rej = false ∧ ∀ q ∈ d.val, CanonQM31 q) ?_ (rej, 0#usize)
    ⟨by simp, fun h => ⟨h, fun k hk => by simp at hk⟩⟩
  · exact key b hb
  · rintro ⟨r', j'⟩ ⟨hj, hinv⟩ x hx
    dsimp only at hj hinv hx
    unfold host_semantic.noncanonical_inputs_loop1.body at hx
    by_cases hlt : j' < 1024#usize
    · rw [if_pos hlt] at hx
      by_cases hr : r' = true
      · subst hr
        simp only [if_true] at hx
        have := Result.ok_injective hx
        subst this
        intro h; simp at h
      · simp only [hr, if_false, Bool.false_eq_true] at hx
        obtain ⟨q, hq, hx⟩ := I1.bind_returns _ _ _ hx
        obtain ⟨nb, hnb, hx⟩ := I1.bind_returns _ _ _ hx
        obtain ⟨r1, hr1, hx⟩ := I1.bind_returns _ _ _ hx
        obtain ⟨j1, hj1, hx⟩ := I1.bind_returns _ _ _ hx
        have e := Result.ok_injective hx
        subst e
        have hjlt : j'.val < 1024 := by simpa using hlt
        have hj1v : j1.val = j'.val + 1 := by
          have : j1 = Usize.wrapping_add j' 1#usize := (Result.ok_injective hj1).symm
          subst this
          exact I2.wrap_add_small platform j' 1#usize (by simp; omega)
        have hr' : r' = false := by simpa using hr
        subst hr'
        have hq' : q = d[j'.val]! := I2.index_read d j' q hq
        show j1.val ≤ 1024 ∧ (r1 = false → rej = false ∧ ∀ k, k < j1.val → CanonQM31 d[k]!)
        refine ⟨by omega, ?_⟩
        intro hr1'
        have hnb' : nb = false := by
          cases nb
          · rfl
          · exfalso
            simp only [if_true] at hr1
            have := Result.ok_injective hr1
            rw [← this] at hr1'
            simp at hr1'
        subst hnb'
        have cq : CanonQM31 q := qm31_noncanonical_false36 q false hnb rfl
        obtain ⟨hr0, hc⟩ := hinv rfl
        refine ⟨hr0, ?_⟩
        rw [hj1v]
        intro k hk
        by_cases hkj : k < j'.val
        · exact hc k hkj
        · have : k = j'.val := by omega
          subst this
          rw [← hq']; exact cq
    · rw [if_neg hlt] at hx
      have e := Result.ok_injective hx
      subst e
      intro hy
      obtain ⟨hr0, hc⟩ := hinv hy
      have hjv : j'.val = 1024 := by
        have : ¬ j'.val < 1024 := by simpa using hlt
        omega
      refine ⟨hr0, ?_⟩
      intro q hq
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      have hdl : d.val.length = 1024 := d.property
      have hkl : k < 1024 := by omega
      have := hc k (by omega)
      rwa [Array.getElem!_Nat_eq, getElem!_pos d.val k hk] at this

theorem noncanonical_loop2_canon36 (platform : I1.PlatformWord64) (d : Array aspis_core.field.QM31 1024#usize)
    (rej : Bool) (b : Bool) (hb : host_semantic.noncanonical_inputs_loop2 d rej 0#usize = ok b) :
    b = false → rej = false ∧ ∀ q ∈ d.val, CanonQM31 q := by
  unfold host_semantic.noncanonical_inputs_loop2 at hb
  have key := I1.loop_return_invariant
    (fun (s : Bool × Usize) => host_semantic.noncanonical_inputs_loop2.body d s.1 s.2)
    (fun s => s.2.val ≤ 1024 ∧ (s.1 = false → rej = false ∧ ∀ k, k < s.2.val → CanonQM31 d[k]!))
    (fun y => y = false → rej = false ∧ ∀ q ∈ d.val, CanonQM31 q) ?_ (rej, 0#usize)
    ⟨by simp, fun h => ⟨h, fun k hk => by simp at hk⟩⟩
  · exact key b hb
  · rintro ⟨r', j'⟩ ⟨hj, hinv⟩ x hx
    dsimp only at hj hinv hx
    unfold host_semantic.noncanonical_inputs_loop2.body at hx
    by_cases hlt : j' < 1024#usize
    · rw [if_pos hlt] at hx
      by_cases hr : r' = true
      · subst hr
        simp only [if_true] at hx
        have := Result.ok_injective hx
        subst this
        intro h; simp at h
      · simp only [hr, if_false, Bool.false_eq_true] at hx
        obtain ⟨q, hq, hx⟩ := I1.bind_returns _ _ _ hx
        obtain ⟨nb, hnb, hx⟩ := I1.bind_returns _ _ _ hx
        obtain ⟨r1, hr1, hx⟩ := I1.bind_returns _ _ _ hx
        obtain ⟨j1, hj1, hx⟩ := I1.bind_returns _ _ _ hx
        have e := Result.ok_injective hx
        subst e
        have hjlt : j'.val < 1024 := by simpa using hlt
        have hj1v : j1.val = j'.val + 1 := by
          have : j1 = Usize.wrapping_add j' 1#usize := (Result.ok_injective hj1).symm
          subst this
          exact I2.wrap_add_small platform j' 1#usize (by simp; omega)
        have hr' : r' = false := by simpa using hr
        subst hr'
        have hq' : q = d[j'.val]! := I2.index_read d j' q hq
        show j1.val ≤ 1024 ∧ (r1 = false → rej = false ∧ ∀ k, k < j1.val → CanonQM31 d[k]!)
        refine ⟨by omega, ?_⟩
        intro hr1'
        have hnb' : nb = false := by
          cases nb
          · rfl
          · exfalso
            simp only [if_true] at hr1
            have := Result.ok_injective hr1
            rw [← this] at hr1'
            simp at hr1'
        subst hnb'
        have cq : CanonQM31 q := qm31_noncanonical_false36 q false hnb rfl
        obtain ⟨hr0, hc⟩ := hinv rfl
        refine ⟨hr0, ?_⟩
        rw [hj1v]
        intro k hk
        by_cases hkj : k < j'.val
        · exact hc k hkj
        · have : k = j'.val := by omega
          subst this
          rw [← hq']; exact cq
    · rw [if_neg hlt] at hx
      have e := Result.ok_injective hx
      subst e
      intro hy
      obtain ⟨hr0, hc⟩ := hinv hy
      have hjv : j'.val = 1024 := by
        have : ¬ j'.val < 1024 := by simpa using hlt
        omega
      refine ⟨hr0, ?_⟩
      intro q hq
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      have hdl : d.val.length = 1024 := d.property
      have hkl : k < 1024 := by omega
      have := hc k (by omega)
      rwa [Array.getElem!_Nat_eq, getElem!_pos d.val k hk] at this

#print axioms noncanonical_loop1_canon36
#print axioms noncanonical_loop2_canon36
end I3
