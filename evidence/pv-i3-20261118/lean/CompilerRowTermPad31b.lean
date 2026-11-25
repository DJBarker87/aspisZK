import CompilerRowTermPad31
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_prover.state_only_hiding
open I2
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

/-- The `for_active` padding step on canonical operands: the result is the field sum row by row, the padding is zero on every
active row (the guard), and the padding sums to zero over all rows (zero on active rows, and the inactive-row sum guard). -/
theorem padding_total31 (platform : I1.PlatformWord64) (h1 padding s6 : Slice aspis_core.field.QM31)
    (active : Array Bool 1024#usize)
    (h : apply_h1_padding_mask_for_active h1 padding active = ok (core.result.Result.Ok (), s6))
    (hc1 : ∀ r, r < 1024 → CanonQM31 h1.val[r]!) (hcp : ∀ r, r < 1024 → CanonQM31 padding.val[r]!) :
    (∀ r, r < 1024 → CanonQM31 s6.val[r]! ∧ absQM31 s6.val[r]! = absQM31 h1.val[r]! + absQM31 padding.val[r]!) ∧
    (∀ r, r < 1024 → active.val[r]! = true → absQM31 padding.val[r]! = 0) ∧
    ∑ r ∈ Finset.range 1024, absQM31 padding.val[r]! = 0 := by
  unfold apply_h1_padding_mask_for_active at h
  try dsimp only at h
  obtain ⟨i1,hi1,h⟩ := I1.bind_returns _ _ _ h
  split at h
  · simp at h
  · try dsimp only at h
    split at h
    · simp at h
    · obtain ⟨b,hb,h⟩ := I1.bind_returns _ _ _ h
      split at h
      · simp at h
      · rename_i hbt
        have hbf : b = false := by simpa using hbt
        subst hbf
        obtain ⟨q,hq,h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨b1,hb1,h⟩ := I1.bind_returns _ _ _ h
        split at h
        · rename_i hb1t
          subst hb1t
          obtain ⟨h11,hh11,h⟩ := I1.bind_returns _ _ _ h
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨_,e⟩ := e
          subst e
          have hz := any_masked_loop26 platform padding active hb
          have hzero : ∀ r, r < 1024 → active.val[r]! = true → absQM31 padding.val[r]! = 0 := by
            intro r hr hact
            rw [hz r hr hact, absQM31_zero]
          refine ⟨fun r hr => add_rows_sum31 platform h1 padding h11 hh11 r hr (hc1 r hr) (hcp r hr),hzero,?_⟩
          have hq0 := qm31_is_zero_true26 q hb1
          obtain ⟨_,hqs⟩ := inactive_sum_spec31 platform padding active q hq hcp
          rw [hq0,absQM31_zero] at hqs
          have : ∑ r ∈ Finset.range 1024, absQM31 padding.val[r]! =
              ∑ r ∈ Finset.range 1024, (if active.val[r]! = true then 0 else absQM31 padding.val[r]!) := by
            apply Finset.sum_congr rfl
            intro r hr
            by_cases ha : active.val[r]! = true
            · rw [if_pos ha]; exact hzero r (Finset.mem_range.mp hr) ha
            · rw [if_neg ha]
          rw [this]; exact hqs.symm
        · simp at h

#print axioms padding_total31
end I3
