import I3HighRangeSum
import I3RangeClone
import I3SelectorIterator
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators

def rangeAt (ranges : Slice (core.ops.range.Range Usize)) (i : Nat) : core.ops.range.Range Usize :=
  ranges.val[i]?.getD {start:=0#usize,«end»:=0#usize}

def highRangesPolynomial (high : Nat → Polynomial QM31Exact)
    (ranges : Slice (core.ops.range.Range Usize)) (count : Nat) : Polynomial QM31Exact :=
  ∑ j ∈ Finset.range count, highRangePolynomial high (rangeAt ranges j).start.val
    ((rangeAt ranges j).end.val-(rangeAt ranges j).start.val)

theorem rangeAt_read (ranges : Slice (core.ops.range.Range Usize)) (j : Nat) (hj : j < ranges.val.length) :
    rangeAt ranges j=ranges.val[j] := by simp [rangeAt,hj]

theorem highRangesPolynomial_succ (high : Nat → Polynomial QM31Exact)
    (ranges : Slice (core.ops.range.Range Usize)) (n : Nat) :
    highRangesPolynomial high ranges (n+1)=highRangesPolynomial high ranges n+
      highRangePolynomial high (rangeAt ranges n).start.val
        ((rangeAt ranges n).end.val-(rangeAt ranges n).start.val) := Finset.sum_range_succ _ _

theorem highRangesPolynomial_degree (high : Nat → Polynomial QM31Exact)
    (ranges : Slice (core.ops.range.Range Usize)) (count d : Nat) (hh : ∀ j, (high j).natDegree ≤ d) :
    (highRangesPolynomial high ranges count).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact highRangePolynomial_degree high _ _ d hh

#print axioms highRangesPolynomial_degree
end I3
