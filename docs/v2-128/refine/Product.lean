import Fits
import Mathlib.Tactic.LinearCombination

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section

open Polynomial

theorem root5 : (AdjoinRoot.root V2.Sound.quintic)^5 = AdjoinRoot.root V2.Sound.quintic + 6 := by
  have h : aeval (AdjoinRoot.root V2.Sound.quintic) V2.Sound.quintic = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  have e : ∀ t : F, aeval t V2.Sound.quintic = t^5-t-6 := by
    intro t
    simp only [V2.Sound.quintic,map_sub,map_pow,aeval_X,map_ofNat]
  rw [e] at h
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp h)

theorem eval5_mul (a b c d e f g h i j : M) :
    let s := b*j+c*i+d*h+e*g
    let t := c*j+d*i+e*h
    let u := d*j+e*i
    let v := e*j
    eval5 (a*f + 6*s) (a*g+b*f+s+6*t) (a*h+b*g+c*f+t+6*u)
      (a*i+b*h+c*g+d*f+u+6*v) (a*j+b*i+c*h+d*g+e*f+v) =
      eval5 a b c d e * eval5 f g h i j := by
  simp only [eval5,map_add,map_mul,map_ofNat]
  generalize hx : AdjoinRoot.root V2.Sound.quintic = x
  have eq := root5
  rw [hx] at eq
  let l := algebraMap M F
  linear_combination -(l b*l j+l c*l i+l d*l h+l e*l g + (l c*l j+l d*l i+l e*l h)*x +
    (l d*l j+l e*l i)*x^2 + l e*l j*x^3) * eq

#print axioms root5
#print axioms eval5_mul
end
end V2.Refine
