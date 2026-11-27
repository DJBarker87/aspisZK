import AspisFirstCubic
import R1FirstFold

namespace AspisRefine
open AspisV5FriConcreteEncoderCommutation AspisV5ComponentCConcreteFoldLinearity

/-- The four signed sums and reciprocal-coordinate weights used by the
source cubic are exactly the unchanged model's radix-four decoder.
This is pure algebra, including zero coordinates; it assumes no fold result. -/
theorem first_circle_rearrangement {E : Type} [Field E]
    (alpha power x y a b c d : E) :
    firstCubic alpha (power/4*(a+b+c+d))
      (power/4*y⁻¹*(a-b+d-c))
      (power/4*x⁻¹*(a+b-c-d))
      (power/4*(x⁻¹*y⁻¹)*(a-b-d+c)) =
      power * coefficientFoldValue alpha
        (radix4Decode (2*y)⁻¹ (-(2*y)⁻¹) (2*x)⁻¹ ![a,b,c,d]) := by
  have hfour : (4 : E)⁻¹ = (2 : E)⁻¹*(2 : E)⁻¹ := by
    rw [show (4 : E) = 2*2 by ring,mul_inv_rev]
  simp only [firstCubic,coefficientFoldValue,radix4Decode,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk,Matrix.head_cons,
    Matrix.tail_cons,div_eq_mul_inv,mul_inv_rev,hfour]
  ring

#print axioms first_circle_rearrangement
end AspisRefine
