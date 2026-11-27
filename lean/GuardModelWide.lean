import FieldInstance54a

/-! Authored model of the second QM31 coordinate of WideExact at c88da9f6fbd,
wide_exact.rs:5-18,27-30,74-89. This file defines predicates only. -/
namespace PTOP.GuardModel
open FieldInstance54

/-- Membership in the largest proper subfield of WideE, in its own representation. -/
def InQM31 (x : WideE) : Prop := x.im = 0

/-- ADDED non-degeneracy restriction on exactly the two named wide challenges. -/
def NonDegenerateValues (kappa alpha0 : WideE) : Prop :=
  ¬ InQM31 kappa ∧ ¬ InQM31 alpha0

end PTOP.GuardModel
