import Priv.P10.Fold

noncomputable section
namespace V2.ZK.Concrete.Fibre
open Sound Sound.RO Honest.Trial MvPolynomial Dependence
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

theorem helperBudget (r : Fin 209 → Fin 254) (h : Function.Injective r) :
    ∑ i, hdeg (r i) ≤ 54176 := by
  let s := Finset.univ.filter (fun i => (r i).val < 8)
  let t := Finset.univ.filter (fun i => 240 ≤ (r i).val)
  have lo : s.card ≤ 8 := by
    rw [← Finset.card_range 8,← Finset.card_image_of_injective s (Fin.val_injective.comp h)]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  have hi : t.card ≤ 14 := by
    rw [← Finset.card_image_of_injective t (Fin.val_injective.comp h)]
    have sub : t.image (Fin.val ∘ r) ⊆ Finset.Ico 240 254 := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2,(r j).isLt⟩
    simpa using Finset.card_le_card sub
  simp only [hdeg,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,
    Finset.card_univ,Fintype.card_fin]
  change s.card * 1024 + 209 * 6 + t.card * 3195 ≤ 54176
  omega

variable (e : Fin orderF ≃ F)
local notation "p" => point e
local notation "ι" => algebraMap F G

attribute [local irreducible] helperMatrix
theorem helperPolynomial (w : Inputs) (hw : good e w) (h : Minor (helperMatrix (p w)) 209) :
    ∃ b : MvPolynomial (Fin 18) F, b ≠ 0 ∧ b.totalDegree ≤ 54176 ∧
      ∀ u, good e u → eval (draw e u) b ≠ 0 → Minor (helperMatrix (p u)) 209 := by
  obtain ⟨r,c,h⟩ := h
  have inj : Function.Injective r := by
    intro i j eq
    by_contra ne
    exact h (Matrix.det_zero_of_row_eq ne (by funext k; simp only [Matrix.submatrix_apply,eq]))
  choose P degrees val using fun i j => helperEntry e (r i) (c j)
  let B : Matrix (Fin 209) (Fin 209) (MvPolynomial (Fin 18) G) := P
  have equal (u) (hu : good e u) :
      eval (ι ∘ draw e u) B.det =
        (∏ i, factor (p u) (r i)) * ((helperMatrix (p u)).submatrix r c).det := by
    have mat : (eval (ι ∘ draw e u)).mapMatrix B =
        Matrix.diagonal (fun i => factor (p u) (r i)) * (helperMatrix (p u)).submatrix r c := by
      ext i j
      rw [Matrix.diagonal_mul]
      exact val i j u hu
    rw [RingHom.map_det,mat,Matrix.det_mul,Matrix.det_diagonal]
  have nm : (∏ i, factor (p w) (r i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => factorNZ _ _)
  have nz : eval (ι ∘ draw e w) B.det ≠ 0 := by rw [equal w hw]; exact mul_ne_zero nm h
  obtain ⟨L,hl⟩ := Module.Projective.exists_dual_ne_zero F nz
  obtain ⟨b,db,eb⟩ := descend B.det L
  refine ⟨b,?_,db.trans ((Honest.degreeRows B _ degrees).trans (helperBudget r inj)),?_⟩
  · intro z
    apply hl
    rw [← eb,z,map_zero]
  intro u hu ne
  refine ⟨r,c,fun z => ne ?_⟩
  rw [eb,equal u hu,z,mul_zero,map_zero]

#print axioms helperBudget
#print axioms helperPolynomial
end V2.ZK.Concrete.Fibre
