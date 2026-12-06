import ValidJoin43c
noncomputable section
namespace I3

/-- A universal trace-independent coefficient of the helper in the generic
copy residual is false. At chi=1, all other values and weights zero, changing
the first producer value from zero to one changes the helper coefficient from
one to zero. This is an algebraic counterexample, not a compiled-input
counterexample to validClear. -/
theorem no_universal_copy_weight43 :
    ¬ ∃ (core : ℚ → ℚ) (weight : ℚ), ∀ pv h : ℚ,
      I3Pole35.residual 1 pv 0 0 0 0 0 0 0 h = core pv + weight * h := by
  rintro ⟨core, weight, h⟩
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  norm_num [I3Pole35.residual] at h00 h01 h10 h11
  linarith

#print axioms no_universal_copy_weight43
end I3
