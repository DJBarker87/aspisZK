import AspisPinnedProductGroups
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase AspisR1 AspisFuture.StageD
open AspisRefine.Pinned
open AspisWeightsModel AspisWeightsFactors AspisWeightsComponents AspisWeightsInactive AspisWeightsLibra
open scoped BigOperators
attribute [local irreducible] word TerminalChallenges Opening0Point Opening1Point PinnedKappa
attribute [local irreducible] ProductNode0695 ProductNode0697 ProductNode0697 ProductNode0697 ProductNode0697 ProductNode0697 ProductNode0708 ProductNode0711 ProductNode0723 ProductNode0697 ProductNode0697 ProductNode0697 ProductNode0697 ProductNode0733 ProductNode0743 ProductNode0754
theorem ProductPart0Shape : groupedInactiveTensor Opening0Point Opening1Point (fun j => eqw (RingHom.id WideExact) ProductRoundList j.val) = ProductNode0796 := by
  have hc (b a : Fin 4) : maskColumn (groupSum (fun j : Fin 64 => eqw (RingHom.id WideExact) ProductRoundList j.val)) ⟨4*b.val+a.val,by have := b.isLt; have := a.isLt; omega⟩ = ProductColumns ⟨4*b.val+a.val,by have := b.isLt; have := a.isLt; omega⟩ := congrFun ProductColumnsShape _
  unfold groupedInactiveTensor inactiveTensor
  simp_rw [hc]
  simp only [ProductNode0755,ProductNode0756,ProductNode0757,ProductNode0758,ProductNode0759,ProductNode0760,ProductNode0761,ProductNode0762,ProductNode0763,ProductNode0764,ProductNode0765,ProductNode0766,ProductNode0767,ProductNode0768,ProductNode0769,ProductNode0770,ProductNode0771,ProductNode0772,ProductNode0773,ProductNode0774,ProductNode0775,ProductNode0776,ProductNode0777,ProductNode0778,ProductNode0779,ProductNode0780,ProductNode0781,ProductNode0782,ProductNode0783,ProductNode0784,ProductNode0785,ProductNode0786,ProductNode0787,ProductNode0788,ProductNode0789,ProductNode0790,ProductNode0791,ProductNode0792,ProductNode0793,ProductNode0794,ProductNode0795,ProductNode0796,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,product_word_one,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> rfl
#print axioms ProductPart0Shape
end AspisRefine.PinnedArithmetic
