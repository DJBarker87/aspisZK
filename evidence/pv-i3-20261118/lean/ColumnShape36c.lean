import ColumnShape36b
import CompilerRowWire27c
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

/-- The `noncanonical_column` loop returning `false` on a column of length 1024: every entry is below `P`. -/
theorem noncanonical_column_loop_canon36 (platform : I1.PlatformWord64) (v : alloc.vec.Vec aspis_core.field.M31)
    (hlen : v.val.length = 1024) (b : Bool)
    (h : host_semantic.noncanonical_column_loop v false 0#usize = ok b) :
    b = false → ∀ y ∈ v.val, CanonM31 y := by
  unfold host_semantic.noncanonical_column_loop at h
  have key := I1.loop_return_invariant
    (fun (s : Bool × Usize) => host_semantic.noncanonical_column_loop.body v s.1 s.2)
    (fun s => s.2.val ≤ v.val.length ∧ (s.1 = false → ∀ k, k < s.2.val → ∀ hk : k < v.val.length, CanonM31 v.val[k]))
    (fun y => y = false → ∀ q ∈ v.val, CanonM31 q) ?_ (false, 0#usize)
    ⟨by simp, by intro _ k hk; simp at hk⟩
  · exact key b h
  · rintro ⟨rej, j⟩ ⟨hj, hinv⟩ r hr
    dsimp only at hj hinv hr
    unfold host_semantic.noncanonical_column_loop.body at hr
    by_cases hlt : j < alloc.vec.Vec.len v
    · rw [if_pos hlt] at hr
      by_cases hrej : rej = true
      · subst hrej
        simp only [if_true] at hr
        have := Result.ok_injective hr
        subst this
        intro h; simp at h
      · simp only [hrej, if_false, Bool.false_eq_true] at hr
        have hjl : j.val < v.val.length := by
          have : j.val < (alloc.vec.Vec.len v).val := hlt
          simpa [alloc.vec.Vec.len] using this
        obtain ⟨m, hm, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨rej1, hrej1, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨j1, hj1, hr⟩ := I1.bind_returns _ _ _ hr
        have e := Result.ok_injective hr
        subst e
        have hj1v : j1.val = j.val + 1 := by
          have : j1 = Usize.wrapping_add j 1#usize := (Result.ok_injective hj1).symm
          subst this
          exact I2.wrap_add_small platform j 1#usize (by simp; omega)
        have hrej_f : rej = false := by simpa using hrej
        subst hrej_f
        obtain ⟨_, hmv⟩ := I2.vec_index_read v j m hm
        show j1.val ≤ v.val.length ∧ (rej1 = false → ∀ k, k < j1.val → ∀ hk : k < v.val.length, CanonM31 v.val[k])
        refine ⟨by omega, ?_⟩
        intro hr1
        have hmp : ¬ m ≥ aspis_core.field.P := by
          intro hge
          rw [if_pos hge] at hrej1
          have := Result.ok_injective hrej1
          rw [← this] at hr1; simp at hr1
        have hmc : CanonM31 m := by
          unfold CanonM31
          simp only [ge_iff_le, UScalar.le_equiv, not_le] at hmp
          simpa [aspis_core.field.P, P] using hmp
        rw [hj1v]
        intro k hk hkl
        by_cases hkj : k < j.val
        · have hrej1' : rej1 = false := hr1
          have hrej1f : rej1 = false := hr1
          have hmp' : (if m ≥ aspis_core.field.P then ok true else ok false : Result Bool) = ok false := by
            rw [if_neg hmp]
          exact hinv rfl k hkj hkl
        · have hkj' : k = j.val := by omega
          subst hkj'
          have hmv' : m = v.val[j.val] := by rw [hmv]; exact getElem!_pos v.val j.val hkl
          rw [← hmv']; exact hmc
    · rw [if_neg hlt] at hr
      have e := Result.ok_injective hr
      subst e
      intro hy q hq
      have hjl : j.val = v.val.length := by
        have : ¬ j.val < (alloc.vec.Vec.len v).val := hlt
        simp only [alloc.vec.Vec.len] at this
        simp at this
        omega
      obtain ⟨k, hkl, rfl⟩ := List.getElem_of_mem hq
      exact hinv hy k (by omega) hkl

/-- `noncanonical_column` returning `false`: length 1024 and every entry below `P`. -/
theorem noncanonical_column_canon36 (platform : I1.PlatformWord64) (v : alloc.vec.Vec aspis_core.field.M31)
    (h : host_semantic.noncanonical_column v = ok false) :
    v.val.length = 1024 ∧ ∀ y ∈ v.val, CanonM31 y := by
  have hl := noncanonical_column_len27 v h
  refine ⟨hl, ?_⟩
  unfold host_semantic.noncanonical_column at h
  by_cases hne : alloc.vec.Vec.len v != 1024#usize
  · simp [hne] at h
  · simp only [hne, Bool.false_eq_true, if_false] at h
    exact noncanonical_column_loop_canon36 platform v hl false h rfl

#print axioms noncanonical_column_loop_canon36
#print axioms noncanonical_column_canon36
end I3
