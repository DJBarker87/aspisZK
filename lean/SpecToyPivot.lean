import SpecAttemptPivot

/-! Pivot restatement of the one pivot-dependent probe of `SpecToy`: `passing_field_min`
(a passing specification forces at least 28 field elements; only the node-injectivity conjunct
of `geo` is used).  The remaining probes of `SpecToy` do not mention the dependent row.
Audit probe, not a non-vacuity result. -/
noncomputable section
open Classical
namespace PTOP.SpecToyPivot
open PTOP.SpecAttemptPivot PTOP.EarlyRows
open PTOP.SpecAttempt (Public)

theorem passing_field_min {F E A B Ch : Type*} [Field F] [Field E]
    [AddCommGroup A] [AddCommGroup B] [Fintype F]
    {n m nq : ℕ} (pivot : Fin n → Bool) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (c : Public F E Ch n m nq) (hp : specPass pivot aSource bSource c) :
    28 ≤ Fintype.card F := by
  rcases hp.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, hn⟩
  simpa using Fintype.card_le_of_injective c.nodes hn

#print axioms passing_field_min
end PTOP.SpecToyPivot
