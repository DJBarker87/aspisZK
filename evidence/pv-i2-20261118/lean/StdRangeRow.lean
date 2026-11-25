import SelectorBoundary5
namespace I2
open Aeneas Aeneas.Std Result ProverAspis

/-- DRAFT: only fresh, uniterated ranges, at the emitted Usize/Usize instantiation.
The default is the emitted external; the parameter permits a satisfiability model. -/
def StdRangeInclusiveContains
    (contains : core.ops.range.RangeInclusive Usize → Usize → Result Bool :=
      core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
        core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize) : Prop :=
  ∀ lo hi x : Usize,
    (do let range ← core.ops.range.RangeInclusive.new lo hi
        contains range x) = ok (decide (lo ≤ x ∧ x ≤ hi))

def rangeContainsModel (range : core.ops.range.RangeInclusive Usize) (x : Usize) : Result Bool :=
  ok (decide (range.start ≤ x ∧ x ≤ range.«end»))

theorem stdRangeInclusiveContains_model : StdRangeInclusiveContains rangeContainsModel := by
  intro lo hi x
  simp only [core.ops.range.RangeInclusive.new, bind_ok, rangeContainsModel]

#print axioms stdRangeInclusiveContains_model
end I2
