import ColumnShape36e
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

theorem canon_of_not_ge36 (v : aspis_core.field.M31) (h : ¬ v ≥ aspis_core.field.P) : CanonM31 v := by
  unfold CanonM31
  simp only [ge_iff_le, UScalar.le_equiv, not_le] at h
  simpa [aspis_core.field.P, P] using h

/-- The emitted write-then-read round trip `qm31_noncanonical` returning `false` means all four limbs of the input
are below `P` (the QM31 round trip of the `noncanonical_inputs` check). -/
theorem qm31_noncanonical_false36 (x : aspis_core.field.QM31) (b : Bool)
    (h : host_semantic.qm31_noncanonical x = ok b) (hb : b = false) : CanonQM31 x := by
  subst hb
  unfold host_semantic.qm31_noncanonical at h
  simp only [lift, bind_ok, Array.to_slice_mut] at h
  obtain ⟨s1, hs1, h⟩ := I1.bind_returns _ _ _ h
  have hl : (Array.to_slice (Array.repeat 16#usize 0#u8)).val.length = 16 := by simp [Array.val_to_slice]
  have e1 := qm31_write36 x _ s1 hl hs1
  have l1 : s1.val.length = 16 := by rw [e1]; simp
  obtain ⟨o, ho, h⟩ := I1.bind_returns _ _ _ h
  have hv : (Array.to_slice (Array.from_slice (Array.repeat 16#usize 0#u8) s1)).val = s1.val := by
    simp [Array.val_to_slice, Array.from_slice_val, l1]
  have k := qm31_from36 x _ (by rw [hv]; exact e1)
  rw [k] at ho
  have eo := Result.ok_injective ho
  have eh := Result.ok_injective h
  by_cases hc : (x.c0.a ≥ aspis_core.field.P ∨ x.c0.b ≥ aspis_core.field.P) ∨
      (x.c1.a ≥ aspis_core.field.P ∨ x.c1.b ≥ aspis_core.field.P)
  · rw [if_pos hc] at eo
    subst eo
    simp at eh
  · rw [if_neg hc] at eo
    have hc' := not_or.mp hc
    have h0 := not_or.mp hc'.1
    have h1 := not_or.mp hc'.2
    exact ⟨⟨canon_of_not_ge36 _ h0.1, canon_of_not_ge36 _ h0.2⟩, ⟨canon_of_not_ge36 _ h1.1, canon_of_not_ge36 _ h1.2⟩⟩

#print axioms qm31_noncanonical_false36

end I3
