import EarlyTraceGuard

/-! The code's per-lane disjunction is the specification's rank equality (spec14).

Code: a lane passes iff its rank is at least `n` or equals `guard_private_rank` (prover.rs:1751-1766).
With at most `n` coordinates and lane support inside the private support, "rank ≥ n" forces the lane
rank to equal `n`, and then the private rank is also `n`; so the disjunction is exactly lane rank =
private rank, the condition of TraceOnto / TraceOntoPrivate.  There is no separate accept case.
Source helper statements only. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace PTOP.GuardChartPivot
variable {K : Type*} [Field K] {R : Type*} [DecidableEq R]

theorem lane_accept_iff_rank_eq {n : ℕ} {S S' A A' : Finset R} (hS : S ⊆ S') (hA : A ⊆ A')
    (hdisj : Disjoint S' A') (raw : R → Fin n → K) :
    (n ≤ Module.finrank K (LinearMap.range (functionalsF S A raw)) ∨
      Module.finrank K (LinearMap.range (functionalsF S A raw)) =
        Module.finrank K (LinearMap.range (functionalsF S' A' raw))) ↔
    Module.finrank K (LinearMap.range (functionalsF S A raw)) =
      Module.finrank K (LinearMap.range (functionalsF S' A' raw)) := by
  have hle := Submodule.finrank_mono (range_functionalsF_mono hS hA hdisj raw)
  have hw := finrank_range_le_width (K := K) (S := S') (A := A') raw
  constructor
  · rintro (h | h) <;> omega
  · exact Or.inr

end PTOP.GuardChartPivot
#print axioms PTOP.GuardChartPivot.lane_accept_iff_rank_eq
