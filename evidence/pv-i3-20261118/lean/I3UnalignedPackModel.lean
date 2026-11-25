import I3PackBaseReadback
import I3ArrayPolynomialUpdate
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def unalignedValuePolynomial (p : Nat → Polynomial QM31Exact) (start count group slot : Nat) : Polynomial QM31Exact :=
  if start ≤ 4*group+slot ∧ 4*group+slot < start+count then p (4*group+slot-start) else 0

def unalignedPackedPolynomial (p : Nat → Polynomial QM31Exact) (start count group : Nat) :=
  towerPackPolynomial (unalignedValuePolynomial p start count group) 0

theorem unalignedValuePolynomial_degree (p : Nat → Polynomial QM31Exact) (start count group slot d : Nat)
    (hp : ∀ k, (p k).natDegree ≤ d) : (unalignedValuePolynomial p start count group slot).natDegree ≤ d := by
  unfold unalignedValuePolynomial
  split_ifs
  · exact hp _
  · simp

theorem unalignedPackedPolynomial_degree (p : Nat → Polynomial QM31Exact) (start count group d : Nat)
    (hp : ∀ k, (p k).natDegree ≤ d) : (unalignedPackedPolynomial p start count group).natDegree ≤ d := by
  apply towerPackPolynomial_degree
  intro i hi
  simpa only [Nat.zero_add] using unalignedValuePolynomial_degree p start count group i d hp

#print core.ops.range.RangeInclusive
#print core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
#print axioms unalignedPackedPolynomial_degree
end I3
