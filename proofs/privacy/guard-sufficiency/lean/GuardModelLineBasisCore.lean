import LateRowsPivot

/-! Symbolic basis-index transport used by the second interpolation family.
The scalar carrier and basis index remain abstract. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.ProtocolRecords PTOP.FoldCoset
variable {E : Type*} [Field E]

theorem lineBasis_double (d : Nat) (x : E) :
    lineBasis (2*d) x = lineBasis d (cheb x) := by
  by_cases hd : d = 0
  · subst d
    simp [lineBasis]
  · have hz : 2*d ≠ 0 := by omega
    have hm : (2*d)%2 = 0 := by omega
    have hdiv : (2*d)/2 = d := by omega
    conv_lhs => rw [lineBasis]
    rw [if_neg hz,if_pos hm,one_mul,hdiv]
    rfl

theorem lineBasis_four (d : Nat) (x : E) :
    lineBasis (4*d) x = lineBasis d (cheb (cheb x)) := by
  have he : 4*d = 2*(2*d) := by omega
  rw [he,lineBasis_double,lineBasis_double]

theorem smallest_lineBasis_four (x : ZMod 3) :
    lineBasis 4 x = lineBasis 1 (cheb (cheb x)) :=
  lineBasis_four 1 x

#print axioms lineBasis_double
#print axioms lineBasis_four
#print axioms smallest_lineBasis_four
end PTOP.GuardModel
