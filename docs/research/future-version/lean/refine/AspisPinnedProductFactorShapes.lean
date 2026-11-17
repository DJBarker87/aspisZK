import AspisPinnedProductShape
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisWeightsFactors AspisFuture.StageD

theorem ProductAlphaAt (j : Fin 10) :
    SelectedOpeningFunctionals.alpha ProductSemantic j =
      TerminalChallenges ⟨15+j.val,by have := j.isLt; omega⟩ := by
  have hj : 15+j.val < 25 := by have := j.isLt; omega
  simp [SelectedOpeningFunctionals.alpha,ProductSemantic,List.getD,hj]

theorem product_scalar_shape {E : Type} [Field E] (a : E) (f : Fin 4 → E) :
    scalarFactor a f = AspisR1.RoundPairing.quarter *
      (f 0*a^0+(f 1*a^3+(f 2*a^2+(f 3*a^1+0)))) := by
  simp only [scalarFactor,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl

theorem product_digit_shape {E : Type} [Field E] (a b : E) (f : Fin 4 → E) :
    digitDot (RingHom.id E) a b f =
      ((1-a)*((1-b)*1)*f 0 + (a*((1-b)*1)*f 1 +
        ((1-a)*(b*1)*f 2+(a*(b*1)*f 3+0)))) := by
  simp only [digitDot,Fin.sum_univ_succ,Fin.sum_univ_zero,eqw,RingHom.id_apply]
  rfl

#print axioms ProductAlphaAt
#print axioms product_scalar_shape
#print axioms product_digit_shape
end AspisRefine.PinnedArithmetic
