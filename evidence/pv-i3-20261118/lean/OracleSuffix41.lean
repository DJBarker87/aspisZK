import OracleComponents41
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows

/-- ADDED: the emitted assignment points enumerate the model suffix cube,
for every function, rather than only for the target oracle. -/
def SuffixEnumeration41 (count rest : Nat) (point : Nat → List QM31Exact)
    (pre : List QM31Exact) (x : QM31Exact) : Prop :=
  ∀ f : List QM31Exact → QM31Exact,
    (∑ i ∈ Finset.range count, f (point i)) =
      cube rest (fun suffix => f (pre ++ x :: suffix))

theorem suffix_sum_transport41 (term : Nat → Polynomial QM31Exact) (count rest : Nat)
    (point : Nat → List QM31Exact) (pre : List QM31Exact) (x : QM31Exact)
    (f : List QM31Exact → QM31Exact)
    (added_pointwise : ∀ i, i < count → (term i).eval x = f (point i))
    (added_enumeration : SuffixEnumeration41 count rest point pre x) :
    (sampleSumPolynomial term count).eval x = cube rest (fun suffix => f (pre ++ x :: suffix)) := by
  rw [sampleSumPolynomial_eval]
  calc
    _ = ∑ i ∈ Finset.range count, f (point i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact added_pointwise i (Finset.mem_range.mp hi)
    _ = _ := added_enumeration f

#print axioms suffix_sum_transport41
end I3
