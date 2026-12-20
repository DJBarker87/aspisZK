import Reduction
import QuinticInverse
import Sums
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

theorem twice_fit {x : U64} {a : M} {n : ℕ} (hx : Fits x n a)
    (bound : 2*n < 18446744073709551616) :
    Fits (U64.wrapping_mul 2#u64 x) (2*n) (2*a) := by
  have h := hx.1
  rw [Fits,u64_mul_no_wrap _ _ (by rw [UScalar.ofNatCore_val_eq]; omega),
    UScalar.ofNatCore_val_eq,Nat.cast_mul,hx.2,Nat.cast_ofNat]
  exact ⟨by omega,rfl⟩

theorem eval_square (a b c d e : M) :
    let s := 2*(b*e+c*d)
    let t := 2*(c*e)+d*d
    let u := 2*(d*e)
    let v := e*e
    eval5 (a*a+6*s) (2*(a*b)+s+6*t) (2*(a*c)+b*b+t+6*u)
      (2*(a*d+b*c)+u+6*v) (2*(a*e+b*d)+c*c+v) = eval5 a b c d e ^ 2 := by
  rw [sq,← eval5_mul]
  congr 1 <;> ring

theorem f_square (x : Quintic) (hx : CanonF x) :
    ∃ z, Quintic.square x = Result.ok z ∧ CanonF z ∧ absF z = absF x ^ 2 := by
  obtain ⟨a,b,c,d,e⟩ := hx
  have c0 := fold_fit (product_fit a a)
  have c1 := fold_fit (twice_fit (product_fit a b) (by decide))
  have c2 := fold_fit (sum_fit (twice_fit (product_fit a c) (by decide)) (product_fit b b) (by decide))
  have c3 := fold_fit (twice_fit (sum_fit (product_fit a d) (product_fit b c) (by decide)) (by decide))
  have c4 := fold_fit (sum_fit (fold_fit (twice_fit (sum_fit (product_fit a e) (product_fit b d)
    (by decide)) (by decide))) (product_fit c c) (by decide))
  have c5 := fold_fit (twice_fit (sum_fit (product_fit b e) (product_fit c d) (by decide)) (by decide))
  have c6 := fold_fit (sum_fit (twice_fit (product_fit c e) (by decide)) (product_fit d d) (by decide))
  have c7 := fold_fit (twice_fit (product_fit d e) (by decide))
  have c8 := fold_fit (product_fit e e)
  obtain ⟨u,eu,hu,ru⟩ := reduce_fit (sum_fit c0 (six_fit c5) (by decide)) (by decide)
  obtain ⟨v,ev,hv,rv⟩ := reduce_fit (sum_fit (sum_fit c1 c5 (by decide)) (six_fit c6) (by decide)) (by decide)
  obtain ⟨w,ew,hw,rw'⟩ := reduce_fit (sum_fit (sum_fit c2 c6 (by decide)) (six_fit c7) (by decide)) (by decide)
  obtain ⟨y,ey,hy,ry⟩ := reduce_fit (sum_fit (sum_fit c3 c7 (by decide)) (six_fit c8) (by decide)) (by decide)
  obtain ⟨z,ez,hz,rz⟩ := reduce_fit (sum_fit c4 c8 (by decide)) (by decide)
  refine ⟨five u v w y z,?_,⟨hu,hv,hw,hy,hz⟩,?_⟩
  · simp only [wide] at eu ev ew ey ez
    simp only [Quintic.square,idx0,idx1,idx2,idx3,idx4,bind_ok,bind_lift,fold_eq,eu,ev,ew,ey,ez,five]
  rw [abs_five,ru,rv,rw',ry,rz]
  exact eval_square _ _ _ _ _

#print axioms twice_fit
#print axioms eval_square
#print axioms f_square
end
end V2.Refine
