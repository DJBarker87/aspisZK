import I3MaskLineRow
import I3SideFoldTotal
import I3CubeCounting
import I3FixedRoundDegree
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem line0_bit_eval (platform : I1.PlatformWord64) (base : Nat → QM31Exact) (a : Nat) (ha : a < 2^9)
    (x : QM31Exact) (i : Nat) (h1 : 1 ≤ i) (h2 : i < 10) :
    (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a)
      (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val i).eval x=
      (if (a/2^(9-i))%2=0 then 0 else 1) := by
  rw [suffix_line_boolean_query platform base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a)
    (round_remaining_shape 0#u32 (by decide)) x i,I2.usizen9_val a (by omega)]
  have hz : (0#u32).val=0 := rfl
  simp only [booleanSuffixQuery,hz]
  have h0 : ¬ i=0 := by omega
  have hp : 0 < i ∧ i < 10 := ⟨by omega,h2⟩
  simp only [h0,if_false,hp,and_self,ite_true]

/-- Extra term on the first round's coordinate line: the two side polynomials at the two low bits. -/
theorem extra_line0_eval (platform : I1.PlatformWord64) (coefficients : Array aspis_core.field.QM31 1024#usize)
    (base : Nat → QM31Exact) (a : Nat) (ha : a < 2^9) (x : QM31Exact) :
    (actualExtraPolynomial coefficients
      (selectorLine (suffixBase base 0#u32 (U32.wrapping_sub 9#u32 0#u32) (I2.usizen9 a)
        (U32.wrapping_sub 9#u32 0#u32).val) (0#u32).val)).eval x=
      (extraSidePolynomial coefficients 0).eval (if (a/2)%2=0 then 0 else 1)+
      (extraSidePolynomial coefficients 1).eval (if a%2=0 then 0 else 1) := by
  unfold actualExtraPolynomial extraPolynomial
  simp only [Polynomial.eval_add,Polynomial.eval_comp]
  rw [line0_bit_eval platform base a ha x 8 (by norm_num) (by norm_num),
    line0_bit_eval platform base a ha x 9 (by norm_num) (by norm_num)]
  simp only [show 9-8=1 from rfl,show 9-9=0 from rfl,pow_one,pow_zero,Nat.div_one]

#print axioms line0_bit_eval
#print axioms extra_line0_eval
end I3
