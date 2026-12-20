import Priv.P10.Lift

noncomputable section
namespace V2.ZK.Concrete.Fibre
open Sound Sound.RO Honest.Trial MvPolynomial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
variable (e : Fin orderF ≃ F)
local notation "p" => point e
local notation "ι" => algebraMap F G
local notation "z" => (fun w => ι (denom (p w)))

theorem dualW (j : ℕ) : GForm e (fun w => z w * dualWeight (p w) j) 3189 := by
  simp only [dualWeight,← map_mul,Finset.mul_sum,← Fin.sum_univ_eq_sum_range]
  apply Form.extend
  apply Form.sum
  intro k
  simp only [mul_left_comm (denom _) (_ ^ _)]
  exact (((kappaForm e).pow k.val).mul (uniformW e k.val j k.isLt)).mono (by omega)

theorem dualL (j : ℕ) : GForm e (fun w => z w * dual (p w) j) 3192 := by
  simp only [dual,div_eq_mul_inv,← mul_assoc,Finset.mul_sum,← Fin.sum_univ_eq_sum_range]
  apply GForm.mul (a := 3192) (b := 0) _ (GForm.const _)
  apply GForm.sum
  intro i
  exact ((dualW e _).mul ((alphaForm e).pow _)).mono (by omega)

def factor (u : Points) (r : ℕ) : G :=
  if r < 92 then ι (scale u r) else if r < 240 then 1 else ι (denom u)

theorem factorNZ (u : Points) (i : ℕ) : factor u i ≠ 0 := by
  unfold factor
  split
  · exact (map_ne_zero ι).mpr (scaleNZ _ _)
  split
  · exact one_ne_zero
  · exact (map_ne_zero ι).mpr (denomNZ _)

theorem foldDegree (r j : ℕ) (h : r < 148) :
    GForm e (fun w => L (p w) r j) 6 := by
  simp only [L,if_pos h,nodeFixed]
  split
  · split
    · exact (((alphaForm e).pow _).mul ((betaForm e).pow _)).mono (by omega)
    · exact GForm.const _
  split
  · exact (((alphaForm e).pow _).mul (GForm.const (a := 0) _)).mono (by omega)
  · exact GForm.const _

theorem foldLast (r j : ℕ) (h : 148 ≤ r) :
    GForm e (fun w => z w * L (p w) r j) 3195 := by
  simp only [L,if_neg (by omega : ¬r < 64),if_neg (by omega : ¬r < 148),div_eq_mul_inv]
  split
  · split
    · simp only [← mul_assoc]
      exact ((dualW e _).mul (GForm.const (a := 0) _)).mono (by decide)
    · simp only [mul_zero]; exact GForm.const _
  split
  · simp only [← mul_assoc,mul_comm (ι (denom _)) (_ ^ _)]
    simp only [mul_assoc (_ ^ _) (ι (denom _)) (dual _ _)]
    exact ((((alphaForm e).pow _).mul (dualL e _)).mul (GForm.const (a := 0) _)).mono (by omega)
  · simp only [mul_zero]; exact GForm.const _

def hdeg (i : Fin 254) := (if i.val < 8 then 1024 else 0) + 6 +
  (if 240 ≤ i.val then 3195 else 0)

attribute [local irreducible] column
theorem helperEntry (i : Fin 254) (j : Fin 817) :
    GForm e (fun w => factor (p w) i * helperMatrix (p w) i j) (hdeg i) := by
  simp only [factor,helperMatrix]
  split
  · rename_i hi
    simp only [← map_mul]
    apply Form.extend
    exact (wEntry e ⟨i.val,hi⟩ _).mono (by simp only [hdeg,deg]; omega)
  split
  · rename_i lt
    simp only [one_mul]
    exact (foldDegree e _ _ (by omega)).mono (by unfold hdeg; omega)
  · exact (foldLast e _ _ (by omega)).mono (by unfold hdeg; split_ifs <;> omega)

#print axioms dualW
#print axioms dualL
#print axioms helperEntry
end V2.ZK.Concrete.Fibre
