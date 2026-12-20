import Priv.P10.Weights

noncomputable section
namespace V2.ZK.Concrete.Fibre
open Sound Sound.RO Honest.Trial MvPolynomial Dependence
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

def deg (i : Fin 92) := if i.val < 8 then 1024 else 0
def scale (p : Points) (r : ℕ) :=
  if 5 ≤ r ∧ r < 8 then Circle.den (p.t ⟨(r-1-4)%3,by omega⟩)^512 else 1

theorem scaleNZ (p : Points) (r : ℕ) : scale p r ≠ 0 := by
  unfold scale
  split
  · exact pow_ne_zero _ (Circle.noPole _)
  · exact one_ne_zero

variable (e : Fin orderF ≃ F)
local notation "p" => point e

theorem wEntry (i : Fin 92) (j : ℕ) :
    Form e (fun w => scale (p w) i * W (p w) i j) (deg i) := by
  by_cases z : i.val = 0
  · simp only [z,scale,W,if_true,if_neg (by decide : ¬(5 ≤ 0 ∧ (0:ℕ) < 8)),one_mul]
    exact Form.const _
  by_cases s : i.val < 8
  · simp only [W,if_neg z,if_pos s,deg]
    by_cases t : 5 ≤ i.val
    · simp only [scale,if_pos (And.intro t s)]
      exact circleForm e (i.val-1) j (by omega)
    · simp only [scale,if_neg (show ¬(5 ≤ i.val ∧ i.val < 8) by omega),one_mul]
      exact (smallWeights e (i.val-1) j (by omega)).mono (by decide)
  simp only [W,if_neg z,if_neg s,scale,if_neg (show ¬(5 ≤ i.val ∧ i.val < 8) by omega),one_mul,
    leaf,nodeFixed]
  exact Form.const _

theorem budget (rows : Fin 91 → Fin 92) (inj : Function.Injective rows) :
    ∑ i, deg (rows i) ≤ 8192 := by
  let s := Finset.univ.filter (fun i => (rows i).val < 8)
  have size : s.card ≤ 8 := by
    rw [← Finset.card_range 8,← Finset.card_image_of_injective s (Fin.val_injective.comp inj)]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  simp only [deg,← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right 1024 size

attribute [local irreducible] spareIndex W

theorem maskPolynomial (w : Inputs) (hw : good e w) (h : Minor (maskW (p w)) 91) :
    ∃ b : MvPolynomial (Fin 18) F, b ≠ 0 ∧ b.totalDegree ≤ 8192 ∧
      ∀ u, good e u → eval (draw e u) b ≠ 0 → Minor (maskW (p u)) 91 := by
  obtain ⟨r,c,h⟩ := h
  have inj : Function.Injective r := by
    intro i j eq
    by_contra ne
    exact h (Matrix.det_zero_of_row_eq ne (by funext k; simp only [Matrix.submatrix_apply,eq]))
  choose P degrees val using fun i j => wEntry e (r i) (spareIndex (c j))
  let B : Matrix (Fin 91) (Fin 91) (MvPolynomial (Fin 18) F) := P
  have equal (u) (hu : good e u) :
      eval (draw e u) B.det =
        (∏ i, scale (p u) (r i)) * ((maskW (p u)).submatrix r c).det := by
    have mat : (eval (draw e u)).mapMatrix B =
        Matrix.diagonal (fun i => scale (p u) (r i)) * (maskW (p u)).submatrix r c := by
      ext i j
      rw [Matrix.diagonal_mul]
      exact val i j u hu
    rw [RingHom.map_det,mat,Matrix.det_mul,Matrix.det_diagonal]
  refine ⟨B.det,?_,(Honest.degreeRows B _ degrees).trans (budget r inj),?_⟩
  · intro z
    have nm : (∏ i, scale (p w) (r i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => scaleNZ _ _)
    have nz := mul_ne_zero nm h
    exact nz ((equal w hw).symm.trans (by rw [z,map_zero]))
  intro u hu nz
  rw [equal u hu] at nz
  exact ⟨r,c,(mul_ne_zero_iff.mp nz).2⟩

#print axioms scaleNZ
#print axioms wEntry
#print axioms budget
#print axioms maskPolynomial
end V2.ZK.Concrete.Fibre
