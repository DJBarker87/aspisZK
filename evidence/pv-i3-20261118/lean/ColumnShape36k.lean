import ColumnShape36j
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- `Variant::coefficients` (a `core::array::from_fn` over a closure that reads `rows[row(i)]`) returns canonical entries
when `rows` are canonical.  Uses the PROVED theorem `I1.std_from_fn_preserves` over the emitted `core.array.from_fn`
(an induction over `Vector.ofFnM`); no std row is involved. -/
theorem variant_coefficients_canon36 (variant : transport.Variant) (d dc : Array aspis_core.field.QM31 1024#usize)
    (hd : ∀ q ∈ d.val, CanonQM31 q)
    (h : transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy variant d = ok dc) :
    ∀ q ∈ dc.val, CanonQM31 q := by
  unfold transport.Variant.coefficients at h
  apply I1.std_from_fn_preserves _ _ _ _ CanonQM31 (fun c : Array aspis_core.field.QM31 1024#usize × transport.Variant =>
      ∀ q ∈ c.1.val, CanonQM31 q) (d, variant) dc hd ?_ h
  intro c i x c' hc he
  change (do
    let (a, v) := c
    let j ← transport.Variant.row v i
    let t ← Array.index_usize a j
    ok (t, c)) = ok (x, c') at he
  obtain ⟨a, v⟩ := c
  obtain ⟨j, hj, he⟩ := I1.bind_returns _ _ _ he
  obtain ⟨t, ht, he⟩ := I1.bind_returns _ _ _ he
  have e := Result.ok_injective he
  have ct := I1.array_index_preserves CanonQM31 a hc j t ht
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨ct, hc⟩

#print axioms variant_coefficients_canon36
end I3
