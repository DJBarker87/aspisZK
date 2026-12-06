import LateRowsPivot

/-! Pivot-independent functionals have the same formulas in the two existing
specification namespaces. Prove their identities at abstract inputs so that
later model transports do not unfold large concrete fibre evaluations. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.EarlyRows PTOP.ProtocolRecords
variable {F : Type*} [Field F]

theorem coefficient_pivot_eq {n r : Nat}
    (order : _root_.Equiv (Fin r) (Fin n → Bool)) (C : Column F n) :
    PTOP.LateRows.coefficient order C = PTOP.LateRowsPivot.coefficient order C := by
  funext j
  rfl

theorem fibre_pivot_eq {r : Nat} (x y : F) (q : Vec F (4*r)) :
    PTOP.LateRows.fibreL x y q = PTOP.LateRowsPivot.fibreL x y q := rfl

theorem circle_pivot_eq {r : Nat} (x y : F) (q : Vec F (4*r)) :
    PTOP.LateRows.circleL x y q = PTOP.LateRowsPivot.circleL x y q := rfl

theorem extraCoefficients_pivot_eq {n r : Nat}
    (order : _root_.Equiv (Fin r) (Fin n → Bool)) (first : Fin 56 → Fin r)
    (C : Column F n) :
    PTOP.LateRows.extraCoefficients order first C =
      PTOP.LateRowsPivot.extraCoefficients order first C := by
  funext j
  rfl

#print axioms coefficient_pivot_eq
#print axioms fibre_pivot_eq
#print axioms circle_pivot_eq
#print axioms extraCoefficients_pivot_eq
end PTOP.GuardModel
