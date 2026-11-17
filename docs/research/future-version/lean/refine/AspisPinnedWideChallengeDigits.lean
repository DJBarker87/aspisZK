import AspisPinnedChallengeDigits
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep AspisCircleGroupOrder

theorem wide_of_digits (s : State) (d : Fin 8 → Fin P)
    (hr : (R0C.ModuloField.blockRank s).val % P^8 = (finFunctionFinEquiv d).val) :
    R0C.ModuloField.ordinary s = R0C.ModuloField.digitsField d := by
  have hs : R0C.ModuloCounting.reduce (by norm_num [P]) (R0C.ModuloField.blockRank s) =
      finFunctionFinEquiv d := Fin.ext hr
  rw [R0C.ModuloField.ordinary,hs,R0C.ModuloField.fieldRank,
    Equiv.trans_apply,Equiv.symm_apply_apply]

theorem gamma_of_digits (s : State) (d : Fin 8 → Fin P)
    (hr : (R0C.ModuloField.blockRank s).val % (P^8-1) + 1 = (finFunctionFinEquiv d).val) :
    R0C.ModuloField.gamma s = R0C.ModuloField.digitsField d := by
  change R0C.ModuloField.fieldRank
    ⟨(R0C.ModuloField.blockRank s).val % (P^8-1) + 1,by rw [hr]; exact (finFunctionFinEquiv d).isLt⟩ = _
  have hs : (⟨(R0C.ModuloField.blockRank s).val % (P^8-1) + 1,by rw [hr]; exact (finFunctionFinEquiv d).isLt⟩ : Fin (P^8)) =
      finFunctionFinEquiv d := Fin.ext hr
  rw [hs,R0C.ModuloField.fieldRank,Equiv.trans_apply,Equiv.symm_apply_apply]

#print axioms wide_of_digits
#print axioms gamma_of_digits
end AspisRefine.PinnedArithmetic
