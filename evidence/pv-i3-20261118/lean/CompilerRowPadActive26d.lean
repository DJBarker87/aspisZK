import CompilerRowPadActive26c
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The `for_active` padding step: on success it adds `padding` to `h1` and the padding is zero on every
active row (the guard), so the result equals `h1` (as field elements) on active rows. -/
theorem padding_for_active26 (platform : I1.PlatformWord64) (h1 padding s6 : Slice aspis_core.field.QM31)
    (active : Array Bool 1024#usize)
    (h : apply_h1_padding_mask_for_active h1 padding active = ok (core.result.Result.Ok (), s6)) :
    ∀ r, r < 1024 → active.val[r]! = true → CanonQM31 h1.val[r]! →
      absQM31 s6.val[r]! = absQM31 h1.val[r]! := by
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
        · obtain ⟨h11,hh11,h⟩ := I1.bind_returns _ _ _ h
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨_,e⟩ := e
          subst e
          intro r hr hact hc
          have hz := any_masked_loop26 platform padding active hb r hr hact
          exact add_rows_zero26 platform h1 padding h11 hh11 r hr hz hc
        · simp at h


#print axioms padding_for_active26
end I3
