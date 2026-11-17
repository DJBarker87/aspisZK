import AspisPinnedArithmeticCertificates
import R1SelectedChallengeMapCore
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisV8R19.SourceDuplexStep
open AspisV8R19.R599CanonicalFieldTuple
open AspisCircleGroupOrder

theorem qm31_of_digits (s : State) (d : Fin 4 → Fin AspisCircleGroupOrder.P)
    (hr : (R0C.ModuloField.blockRank s).val % AspisCircleGroupOrder.P^4 =
      (finFunctionFinEquiv d).val) :
    R0P.SemSource.qm31Sample s = tupleFieldEquiv d := by
  have hs : R0C.ModuloCounting.reduce (by norm_num [AspisCircleGroupOrder.P])
      (R0C.ModuloField.blockRank s) = finFunctionFinEquiv d := Fin.ext hr
  rw [R0P.SemSource.qm31Sample,hs,R0P.SemSource.qm31Rank,
    Equiv.trans_apply,Equiv.symm_apply_apply]

#print axioms qm31_of_digits
end AspisRefine.PinnedArithmetic
