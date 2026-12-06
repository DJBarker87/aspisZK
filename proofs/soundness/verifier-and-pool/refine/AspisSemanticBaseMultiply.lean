import AspisCM31MulRefine
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- Canonical base-word multiplication, with its ordinary tower numeral. -/
theorem mul_base_word_refines (x : aspis_core.field.QM31) (y : aspis_core.field.M31)
    (hx : CanonQM31 x) (hy : CanonM31 y) :
    ∃ out, aspis_core.field.QM31.mul_m31 x y = .ok out ∧ CanonQM31 out ∧
      absQM31 out=absQM31 x*(y.val : QM31Exact) := by
  obtain ⟨out,ho,co,eo⟩ := qm31_mul_m31_refines x y hx hy
  exact ⟨out,ho,co,by simpa only [absM31,map_natCast] using eo⟩

#print axioms mul_base_word_refines
end AspisRefine.Semantic
