import I3PackedLinearPolynomial
noncomputable section
namespace I3
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def fourValue {F : Type*} (a b c d : F) (r : Nat) : F := match r with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def packedLimbFormula {F : Type*} [CommRing F] (t : Nat → Nat → F) (l : Nat) : F :=
  match l with
  | 0 => t 0 0-t 1 1+2*t 2 2-t 2 3-t 3 2-2*t 3 3
  | 1 => t 0 1+t 1 0+t 2 2+2*t 2 3+2*t 3 2-t 3 3
  | 2 => t 0 2-t 1 3+t 2 0-t 3 1
  | _ => t 0 3+t 1 2+t 2 1+t 3 0

theorem towerPack4_limb_formula (a b c d : QM31Exact) (l : Fin 4) :
    limbProjection l (towerPack4 a b c d)=
      packedLimbFormula (fun r k => limbProjection (⟨k%4,Nat.mod_lt _ (by decide)⟩ : Fin 4) (fourValue a b c d r)) l.val := by
  have h1 : QuadraticAlgebra.re (1 : CM31Exact)=1 := rfl
  have h0 : QuadraticAlgebra.im (1 : CM31Exact)=0 := rfl
  fin_cases l <;>
    dsimp [towerPack4,towerBasis,complexI,packedLimbFormula,fourValue,limbProjection,
      QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QM31Exact,CM31Exact,qm31R]
  all_goals simp [-QuadraticAlgebra.C_eq_algebraMap,QuadraticAlgebra.algebraMap_eq,h1,h0] <;> ring

#print axioms towerPack4_limb_formula
end I3
