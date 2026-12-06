import CompilerRowPadActive26
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem any_masked_step26 (masked is_active : Bool) (v : aspis_core.field.QM31) (r : Bool)
    (h : any_active_row_masked_step masked is_active v = ok r) (hr : r = false) :
    masked = false ∧ (is_active = true → v = aspis_core.field.QM31.ZERO) := by
  unfold any_active_row_masked_step at h
  cases is_active
  · simp at h
    subst hr
    exact ⟨h,by simp⟩
  · simp only [ite_true] at h
    obtain ⟨b,hb,h⟩ := I1.bind_returns _ _ _ h
    cases b
    · simp at h
      subst hr
      simp at h
    · simp only [ite_true] at h
      subst hr
      exact ⟨Result.ok_injective h,fun _ => qm31_is_zero_true26 v hb⟩

theorem any_masked_loop26 (platform : I1.PlatformWord64) (padding : Slice aspis_core.field.QM31)
    (active : Array Bool 1024#usize)
    (h : any_active_row_masked padding active = ok false) :
    ∀ j, j < 1024 → active.val[j]! = true → padding.val[j]! = aspis_core.field.QM31.ZERO := by
  unfold any_active_row_masked any_active_row_masked_loop at h
  obtain ⟨zr,hzr,vzr⟩ := trace_rows26 platform
  have key := I1.loop_return_invariant
    (fun p => any_active_row_masked_loop.body padding active p.1 p.2)
    (fun p => p.2.val ≤ 1024 ∧ (p.1 = false → ∀ j, j < p.2.val → active.val[j]! = true →
      padding.val[j]! = aspis_core.field.QM31.ZERO))
    (fun b => b = false → ∀ j, j < 1024 → active.val[j]! = true → padding.val[j]! = aspis_core.field.QM31.ZERO)
    (by
      rintro ⟨masked,row⟩ ⟨hle,hinv⟩ r hr
      dsimp only at hle hinv hr
      unfold any_active_row_masked_loop.body at hr
      obtain ⟨i,hi,hr⟩ := I1.bind_returns _ _ _ hr
      have hiz := Result.ok_injective (hi.symm.trans hzr)
      subst hiz
      by_cases hrow : row < i
      · simp only [hrow,ite_true] at hr
        have hr1 : row.val < 1024 := by
          have := hrow; simp [UScalar.lt_equiv,vzr] at this; exact this
        obtain ⟨b,hb,hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨q,hq,hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨m1,hm,hr⟩ := I1.bind_returns _ _ _ hr
        simp only [lift,bind_ok] at hr
        have e := Result.ok_injective hr
        subst e
        have hw := I2.wrap_add_small platform row 1#usize (by simp; omega)
        have eb := I2.index_read active row b hb
        have eq := slice_index_read26 padding row q hq
        refine ⟨by rw [hw]; simp; omega,?_⟩
        intro hm0 j hj hact
        obtain ⟨hm1,hz⟩ := any_masked_step26 masked b q m1 hm hm0
        rw [hw] at hj
        by_cases hjr : j < row.val
        · exact hinv hm1 j hjr hact
        · have : j = row.val := by simp at hj; omega
          subst this
          rw [← eq]
          apply hz
          rw [eb,Array.getElem!_Nat_eq]; exact hact
      · simp only [hrow,ite_false] at hr
        have e := Result.ok_injective hr
        subst e
        intro hm0 j hj hact
        have : 1024 ≤ row.val := by
          have := hrow; simp [UScalar.lt_equiv,vzr] at this; exact this
        exact hinv hm0 j (by omega) hact)
    (false,0#usize) ⟨by simp,by intro _ j hj; simp at hj⟩ false h
  exact key rfl

#print axioms any_masked_loop26
end I3
