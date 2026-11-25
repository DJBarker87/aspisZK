import I3SuffixBaseClosed
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def booleanSuffixQuery (base : Nat → QM31Exact) (round assignment : Nat) (x : QM31Exact) (i : Nat) : QM31Exact :=
  if i=round then x else if round < i ∧ i < 10 then
    (if (assignment/2^(9-i))%2=0 then 0 else 1) else base i

theorem suffix_line_boolean_query (platform : I1.PlatformWord64) (base : Nat → QM31Exact)
    (round remaining : U32) (assignment : Usize) (hr : round.val+remaining.val=9)
    (x : QM31Exact) (i : Nat) :
    (selectorLine (suffixBase base round remaining assignment remaining.val) round.val i).eval x=
      booleanSuffixQuery base round.val assignment.val x i := by
  by_cases he : i=round.val
  · simp only [selectorLine,booleanSuffixQuery,he,ite_true,Polynomial.eval_X]
  · simp only [selectorLine,booleanSuffixQuery,he,ite_false,Polynomial.eval_C]
    exact suffix_base_boolean platform base round remaining assignment hr i

#print axioms suffix_line_boolean_query
end I3
