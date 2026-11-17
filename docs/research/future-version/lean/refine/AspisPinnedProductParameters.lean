import AspisPinnedProductChunk00
import AspisPinnedChallengeDigits
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 AspisRefine.Pinned
def ProductParameter0Digits : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨1606372588,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1964948915,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1927659398,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1846765263,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem ProductParameter0Rank : (R0C.ModuloField.blockRank reply0077).val % AspisCircleGroupOrder.P^4 = (finFunctionFinEquiv ProductParameter0Digits).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,ProductParameter0Digits,reply0077,byteState,octets,AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem ProductParameter0Sample : R0P.SemSource.qm31Sample reply0077 = ProductParameter0.re := by
  rw [qm31_of_digits _ ProductParameter0Digits ProductParameter0Rank]
  rfl
theorem ProductParameter0Outside : ProductParameter0.re.im ≠ 0 := by
  intro h
  have hr := congrArg QuadraticAlgebra.re h
  change (1927659398 : ZMod AspisCircleGroupOrder.P) = 0 at hr
  have hd := (ZMod.natCast_eq_zero_iff 1927659398 AspisCircleGroupOrder.P).mp hr
  norm_num [AspisCircleGroupOrder.P] at hd
theorem ProductParameter0Embedded : LiteralOpeningView.eK ProductParameter0.re = ProductParameter0 := by rfl
#print axioms ProductParameter0Embedded
#print axioms ProductParameter0Rank
#print axioms ProductParameter0Sample
#print axioms ProductParameter0Outside
def ProductParameter1Digits : Fin 4 → Fin AspisCircleGroupOrder.P := ![⟨180753140,by norm_num [AspisCircleGroupOrder.P]⟩,⟨806197302,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1896576299,by norm_num [AspisCircleGroupOrder.P]⟩,⟨1330477368,by norm_num [AspisCircleGroupOrder.P]⟩]
theorem ProductParameter1Rank : (R0C.ModuloField.blockRank reply0080).val % AspisCircleGroupOrder.P^4 = (finFunctionFinEquiv ProductParameter1Digits).val := by
  rw [R0C.ModuloField.blockRank_value,finFunctionFinEquiv_apply]
  norm_num [Fin.sum_univ_succ,ProductParameter1Digits,reply0080,byteState,octets,AspisCircleGroupOrder.P,Matrix.cons_val_zero,Matrix.cons_val_succ]
theorem ProductParameter1Sample : R0P.SemSource.qm31Sample reply0080 = ProductParameter1.re := by
  rw [qm31_of_digits _ ProductParameter1Digits ProductParameter1Rank]
  rfl
theorem ProductParameter1Outside : ProductParameter1.re.im ≠ 0 := by
  intro h
  have hr := congrArg QuadraticAlgebra.re h
  change (1896576299 : ZMod AspisCircleGroupOrder.P) = 0 at hr
  have hd := (ZMod.natCast_eq_zero_iff 1896576299 AspisCircleGroupOrder.P).mp hr
  norm_num [AspisCircleGroupOrder.P] at hd
theorem ProductParameter1Embedded : LiteralOpeningView.eK ProductParameter1.re = ProductParameter1 := by rfl
#print axioms ProductParameter1Embedded
#print axioms ProductParameter1Rank
#print axioms ProductParameter1Sample
#print axioms ProductParameter1Outside
end AspisRefine.PinnedArithmetic
