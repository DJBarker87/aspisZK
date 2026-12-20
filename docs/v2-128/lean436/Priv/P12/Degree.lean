import Priv.P10.Fold

noncomputable section
namespace V2.ZK.Concrete.Fibre.Four
open Sound Sound.RO Honest.Trial Dependence MvPolynomial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

/-- Extend the coordinate function by zero outside the power basis. -/
def component (k : ℕ) : G →ₗ[F] F :=
  let b := AdjoinRoot.powerBasis field_tower.1.ne_zero
  if h : k < b.dim then b.basis.coord ⟨k,h⟩ else 0

theorem componentValue (k : ℕ) (z : G) :
    component k z = coord field_tower.1.ne_zero z k := by
  simp only [component,coord]
  split <;> rfl

variable (e : Fin orderF ≃ F)
local notation "P" => point e

theorem project {a : ℕ} {f : Inputs → G} {s : Inputs → F}
    (k : ℕ) (h : GForm e (fun x => algebraMap F G (s x) * f x) a) :
    Form e (fun x => s x * coord field_tower.1.ne_zero (f x) k) a := by
  obtain ⟨g,d,v⟩ := h
  obtain ⟨q,dq,eq⟩ := descend g (component k)
  refine ⟨q,dq.trans d,fun x hx => ?_⟩
  rw [eq,v x hx]
  dsimp only
  rw [← Algebra.smul_def,map_smul,smul_eq_mul,componentValue]

def multiplier (u : Points) (r : ℕ) :=
  if r < 92 then scale u r else if r < 388 then 1 else denom u

theorem nonzero (u : Points) (r : ℕ) : multiplier u r ≠ 0 := by
  unfold multiplier
  split
  · exact scaleNZ _ _
  split
  · exact one_ne_zero
  · exact denomNZ _

def cost (r : Fin 416) :=
  (if r.val < 8 then 1024 else 0) + 6 + (if 388 ≤ r.val then 3195 else 0)

attribute [local irreducible] column W L

theorem entry (i : Fin 416) (j : Fin 744) :
    Form e (fun w => multiplier (P w) i * maskMatrix (P w) i j) (cost i) := by
  simp only [maskMatrix,multiplier]
  split
  · rename_i h
    exact (wEntry e ⟨i.val,h⟩ _).mono (by simp only [deg,cost]; omega)
  split
  · apply project
    simp only [map_one,one_mul]
    exact (foldDegree e _ _ (by omega)).mono (by unfold cost; omega)
  · apply project
    exact (foldLast e _ _ (by omega)).mono (by unfold cost; split_ifs <;> omega)

theorem degree (r : Fin 319 → Fin 416) (h : Function.Injective r) :
    ∑ i, cost (r i) ≤ 99566 := by
  let s := Finset.univ.filter (fun i => (r i).val < 8)
  let t := Finset.univ.filter (fun i => 388 ≤ (r i).val)
  have lo : s.card ≤ 8 := by
    rw [← Finset.card_range 8,← Finset.card_image_of_injective s (Fin.val_injective.comp h)]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  have hi : t.card ≤ 28 := by
    rw [← Finset.card_image_of_injective t (Fin.val_injective.comp h)]
    have sub : t.image (Fin.val ∘ r) ⊆ Finset.Ico 388 416 := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2,(r j).isLt⟩
    simpa using Finset.card_le_card sub
  simp only [cost,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,
    Finset.card_univ,Fintype.card_fin]
  change s.card * 1024 + 319 * 6 + t.card * 3195 ≤ 99566
  omega

attribute [local irreducible] maskMatrix
theorem polynomial (x : Fin 18 → F) (h : Minor (maskMatrix (artificial x)) 319) :
    ∃ b : MvPolynomial (Fin 18) F, b ≠ 0 ∧ b.totalDegree ≤ 99566 ∧
      ∀ i, circleOK e i → eval (Sampling.draw e i) b ≠ 0 →
        Minor (maskMatrix (fixedPoints e i)) 319 := by
  obtain ⟨r,c,h⟩ := h
  have inj : Function.Injective r := by
    intro i j eq
    by_contra ne
    exact h (Matrix.det_zero_of_row_eq ne (by funext k; simp only [Matrix.submatrix_apply,eq]))
  choose A degrees val using fun i j => entry e (r i) (c j)
  let B : Matrix (Fin 319) (Fin 319) (MvPolynomial (Fin 18) F) := A
  have equal (u) (hu : good e u) :
      eval (draw e u) B.det =
        (∏ i, multiplier (P u) (r i)) * ((maskMatrix (P u)).submatrix r c).det := by
    have mat : (eval (draw e u)).mapMatrix B =
        Matrix.diagonal (fun i => multiplier (P u) (r i)) * (maskMatrix (P u)).submatrix r c := by
      ext i j
      rw [Matrix.diagonal_mul]
      exact val i j u hu
    rw [RingHom.map_det,mat,Matrix.det_mul,Matrix.det_diagonal]
  refine ⟨B.det,?_,(Honest.degreeRows B _ degrees).trans (degree r inj),?_⟩
  · intro z
    have nm : (∏ i, multiplier (artificial x) (r i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => nonzero _ _)
    exact mul_ne_zero nm h ((equal (.inr x) trivial).symm.trans (by rw [z,map_zero]))
  intro i hi nz
  have ne : eval (draw e (.inl i)) B.det ≠ 0 := nz
  rw [equal (.inl i) hi] at ne
  exact ⟨r,c,(mul_ne_zero_iff.mp ne).2⟩

#print axioms componentValue
#print axioms project
#print axioms nonzero
#print axioms entry
#print axioms degree
#print axioms polynomial
end V2.ZK.Concrete.Fibre.Four
