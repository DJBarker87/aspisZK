import nkwallet.mask.RankUpperNK
import Rank5.Priv.P12.Fibre
import Rank5.Priv.P10.Helper

/-!
# Polynomial Degree Bounds and Node-Scan Schwartz-Zippel Lemmas for `V2-PIN-8` / `NKSPLIT`

Because `W_NK p r j = W p r j` for every `r ≠ 0` and `W_NK p 0 j = if inactiveBoolNK j then 1 else 0`
is a constant (`degree 0`), every polynomial degree bound in `Rank5/Priv/P10` and `Rank5/Priv/P12`
transfers verbatim to the 809-inactive-row NK matrices (`maskW_NK`, `helperMatrixNK`,
`directMatrixNK`) with identical degrees:
- `maskPolynomialNK`: degree `≤ 8,192`
- `helperPolynomialNK`: degree `≤ 54,176`
- `directPolynomialNK`: degree `≤ 99,566`
- `testNodesNK` (for `allFourNK` over the 21 line nodes): degree `≤ 188,190`.
-/

noncomputable section
namespace V2.NKWallet.Mask.DegreeNK

open MvPolynomial
open V2.Sound V2.Sound.RO
open V2.ZK5.Concrete V2.ZK5.Concrete.Dependence V2.ZK5.Concrete.Fibre
open V2.ZK5.Concrete.Fibre.Four V2.ZK5.Honest V2.ZK5.Honest.Trial
open V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Mask.RankUpper
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. Challenge-space polynomial degree bounds (`8,192`, `54,176`, `99,566`) -/

section Challenges
variable (e : Fin orderF ≃ F)
local notation "p" => point e
local notation "ι" => algebraMap F G
local notation "z" => (fun w => ι (denom (p w)))

theorem wEntryNK (i : Fin 92) (j : ℕ) :
    Form e (fun w => scale (p w) i * W_NK (p w) i j) (deg i) := by
  by_cases hz : i.val = 0
  · simp only [hz, scale, W_NK, if_true, if_neg (by decide : ¬(5 ≤ 0 ∧ (0 : ℕ) < 8)), one_mul]
    exact Form.const _
  · have heq : (fun w => scale (p w) i * W_NK (p w) i j) =
        (fun w => scale (p w) i * W (p w) i j) := by
      funext w; rw [W_NK_eq_W_of_ne_zero _ _ _ hz]
    rw [heq]
    exact wEntry e i j

theorem uniformWNK (k j : ℕ) (hk : k < 8) :
    Form e (fun w => denom (p w) * W_NK (p w) k j) 3182 := by
  by_cases hz : k = 0
  · subst hz
    have a := scaleForm e 5
    have b := scaleForm e 6
    have c := scaleForm e 7
    have hmul : Form e (fun w => denom (p w) * W_NK (p w) 0 j) (3072 + 110) := by
      apply ((a.mul b).mul c).mul (b := 110)
      simp only [W_NK, if_true]
      exact Form.const _
    exact hmul
  · have heq : (fun w => denom (p w) * W_NK (p w) k j) =
        (fun w => denom (p w) * W (p w) k j) := by
      funext w; rw [W_NK_eq_W_of_ne_zero _ _ _ hz]
    rw [heq]
    exact uniformW e k j hk

theorem dualWNK (j : ℕ) : GForm e (fun w => z w * dualWeight_NK (p w) j) 3189 := by
  simp only [dualWeight_NK, ← map_mul, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  apply Form.extend
  apply Form.sum
  intro k
  simp only [mul_left_comm (denom _) (_ ^ _)]
  exact (((kappaForm e).pow k.val).mul (uniformWNK e k.val j k.isLt)).mono (by omega)

theorem dualLNK (j : ℕ) : GForm e (fun w => z w * dual_NK (p w) j) 3192 := by
  simp only [dual_NK, div_eq_mul_inv, ← mul_assoc, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  apply GForm.mul (a := 3192) (b := 0) _ (GForm.const _)
  apply GForm.sum
  intro i
  exact ((dualWNK e _).mul ((alphaForm e).pow _)).mono (by omega)

theorem foldDegreeNK (r j : ℕ) (h : r < 148) :
    GForm e (fun w => L_NK (p w) r j) 6 := by
  simp only [L_NK, if_pos h, nodeFixed]
  split
  · split
    · exact (((alphaForm e).pow _).mul ((betaForm e).pow _)).mono (by omega)
    · exact GForm.const _
  split
  · exact (((alphaForm e).pow _).mul (GForm.const (a := 0) _)).mono (by omega)
  · exact GForm.const _

theorem foldLastNK (r j : ℕ) (h : 148 ≤ r) :
    GForm e (fun w => z w * L_NK (p w) r j) 3195 := by
  simp only [L_NK, if_neg (by omega : ¬ r < 64), if_neg (by omega : ¬ r < 148), div_eq_mul_inv]
  split
  · split
    · simp only [← mul_assoc]
      exact ((dualWNK e _).mul (GForm.const (a := 0) _)).mono (by decide)
    · simp only [mul_zero]; exact GForm.const _
  split
  · simp only [← mul_assoc, mul_comm (ι (denom _)) (_ ^ _)]
    simp only [mul_assoc (_ ^ _) (ι (denom _)) (dual_NK _ _)]
    exact ((((alphaForm e).pow _).mul (dualLNK e _)).mul (GForm.const (a := 0) _)).mono (by omega)
  · simp only [mul_zero]; exact GForm.const _

attribute [local irreducible] column spareIndex W_NK L_NK

theorem maskPolynomialNK (w : Inputs) (hw : good e w) (h : Minor (maskW_NK (p w)) 91) :
    ∃ b : MvPolynomial (Fin 18) F, b ≠ 0 ∧ b.totalDegree ≤ 8192 ∧
      ∀ u, good e u → eval (draw e u) b ≠ 0 → Minor (maskW_NK (p u)) 91 := by
  obtain ⟨r, c, h⟩ := h
  have inj : Function.Injective r := by
    intro i j eq
    by_contra ne
    exact h (Matrix.det_zero_of_row_eq ne (by funext k; simp only [Matrix.submatrix_apply, eq]))
  choose P degrees val using fun i j => wEntryNK e (r i) (column (fun t => !selected t) (c j).val)
  let B : Matrix (Fin 91) (Fin 91) (MvPolynomial (Fin 18) F) := P
  have equal (u) (hu : good e u) :
      eval (draw e u) B.det =
        (∏ i, scale (p u) (r i)) * ((maskW_NK (p u)).submatrix r c).det := by
    have mat : (eval (draw e u)).mapMatrix B =
        Matrix.diagonal (fun i => scale (p u) (r i)) * (maskW_NK (p u)).submatrix r c := by
      ext i j
      rw [Matrix.diagonal_mul]
      exact val i j u hu
    rw [RingHom.map_det, mat, Matrix.det_mul, Matrix.det_diagonal]
  refine ⟨B.det, ?_, (V2.ZK5.Honest.degreeRows B _ degrees).trans (budget r inj), ?_⟩
  · intro hz
    have nm : (∏ i, scale (p w) (r i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => scaleNZ _ _)
    exact mul_ne_zero nm h ((equal w hw).symm.trans (by rw [hz, map_zero]))
  intro u hu nz
  rw [equal u hu] at nz
  exact ⟨r, c, (mul_ne_zero_iff.mp nz).2⟩

theorem helperEntryNK (i : Fin 254) (j : Fin 809) :
    GForm e (fun w => Fibre.factor (p w) i * helperMatrixNK (p w) i j) (hdeg i) := by
  simp only [Fibre.factor, helperMatrixNK]
  split
  · rename_i hi
    simp only [← map_mul]
    apply Form.extend
    exact (wEntryNK e ⟨i.val, hi⟩ _).mono (by simp only [hdeg, deg]; omega)
  split
  · rename_i lt
    simp only [one_mul]
    exact (foldDegreeNK e _ _ (by omega)).mono (by unfold hdeg; omega)
  · exact (foldLastNK e _ _ (by omega)).mono (by unfold hdeg; split_ifs <;> omega)

theorem helperPolynomialNK (w : Inputs) (hw : good e w) (h : Minor (helperMatrixNK (p w)) 209) :
    ∃ b : MvPolynomial (Fin 18) F, b ≠ 0 ∧ b.totalDegree ≤ 54176 ∧
      ∀ u, good e u → eval (draw e u) b ≠ 0 → Minor (helperMatrixNK (p u)) 209 := by
  obtain ⟨r, c, h⟩ := h
  have inj : Function.Injective r := by
    intro i j eq
    by_contra ne
    exact h (Matrix.det_zero_of_row_eq ne (by funext k; simp only [Matrix.submatrix_apply, eq]))
  choose P degrees val using fun i j => helperEntryNK e (r i) (c j)
  let B : Matrix (Fin 209) (Fin 209) (MvPolynomial (Fin 18) G) := P
  have equal (u) (hu : good e u) :
      eval (ι ∘ draw e u) B.det =
        (∏ i, Fibre.factor (p u) (r i)) * ((helperMatrixNK (p u)).submatrix r c).det := by
    have mat : (eval (ι ∘ draw e u)).mapMatrix B =
        Matrix.diagonal (fun i => Fibre.factor (p u) (r i)) * (helperMatrixNK (p u)).submatrix r c := by
      ext i j
      rw [Matrix.diagonal_mul]
      exact val i j u hu
    rw [RingHom.map_det, mat, Matrix.det_mul, Matrix.det_diagonal]
  have nm : (∏ i, Fibre.factor (p w) (r i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => factorNZ _ _)
  have nz : eval (ι ∘ draw e w) B.det ≠ 0 := by rw [equal w hw]; exact mul_ne_zero nm h
  obtain ⟨L, hl⟩ := Module.Projective.exists_dual_ne_zero F nz
  obtain ⟨b, db, eb⟩ := descend B.det L
  refine ⟨b, ?_, db.trans ((V2.ZK5.Honest.degreeRows B _ degrees).trans (helperBudget r inj)), ?_⟩
  · intro hz
    apply hl
    rw [← eb, hz, map_zero]
  intro u hu ne
  refine ⟨r, c, fun hz => ne ?_⟩
  rw [eb, equal u hu, hz, mul_zero, map_zero]

theorem directEntryNK (i : Fin 416) (j : Fin 744) :
    Form e (fun w => multiplier (p w) i * directMatrixNK (p w) i j) (Fibre.Four.cost i) := by
  simp only [directMatrixNK, multiplier]
  split
  · rename_i h
    exact (wEntryNK e ⟨i.val, h⟩ _).mono (by simp only [deg, Fibre.Four.cost]; omega)
  split
  · apply Fibre.Four.project
    simp only [map_one, one_mul]
    exact (foldDegreeNK e _ _ (by omega)).mono (by unfold Fibre.Four.cost; omega)
  · apply Fibre.Four.project
    exact (foldLastNK e _ _ (by omega)).mono (by unfold Fibre.Four.cost; split_ifs <;> omega)

attribute [local irreducible] directMatrixNK
theorem directPolynomialNK (x : Fin 18 → F) (h : Minor (directMatrixNK (artificial x)) 319) :
    ∃ b : MvPolynomial (Fin 18) F, b ≠ 0 ∧ b.totalDegree ≤ 99566 ∧
      ∀ i, circleOK e i → eval (Sampling.draw e i) b ≠ 0 →
        Minor (directMatrixNK (fixedPoints e i)) 319 := by
  obtain ⟨r, c, h⟩ := h
  have inj : Function.Injective r := by
    intro i j eq
    by_contra ne
    exact h (Matrix.det_zero_of_row_eq ne (by funext k; simp only [Matrix.submatrix_apply, eq]))
  choose A degrees val using fun i j => directEntryNK e (r i) (c j)
  let B : Matrix (Fin 319) (Fin 319) (MvPolynomial (Fin 18) F) := A
  have equal (u) (hu : good e u) :
      eval (draw e u) B.det =
        (∏ i, multiplier (p u) (r i)) * ((directMatrixNK (p u)).submatrix r c).det := by
    have mat : (eval (draw e u)).mapMatrix B =
        Matrix.diagonal (fun i => multiplier (p u) (r i)) * (directMatrixNK (p u)).submatrix r c := by
      ext i j
      rw [Matrix.diagonal_mul]
      exact val i j u hu
    rw [RingHom.map_det, mat, Matrix.det_mul, Matrix.det_diagonal]
  refine ⟨B.det, ?_, (V2.ZK5.Honest.degreeRows B _ degrees).trans (Fibre.Four.degree r inj), ?_⟩
  · intro hz
    have nm : (∏ i, multiplier (artificial x) (r i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => Four.nonzero _ _)
    exact mul_ne_zero nm h ((equal (.inr x) trivial).symm.trans (by rw [hz, map_zero]))
  intro i hi nz
  have ne : eval (draw e (.inl i)) B.det ≠ 0 := nz
  rw [equal (.inl i) hi] at ne
  exact ⟨r, c, (mul_ne_zero_iff.mp ne).2⟩

end Challenges

/-! ## 2. Line-node polynomial (`188,190`) and permutation invariance for `allFourNK` -/

section LineNodes
variable (p : Points)

theorem weightEntryNK (r j : ℕ) : Entry (fun x => W_NK (atNodes p x) r j) := by
  by_cases h : r < 8
  · by_cases hz : r = 0
    · simp only [W_NK, if_pos hz]; exact constant _
    · simp only [W_NK, if_neg hz, if_pos h, weights, shifted, atNodes]; exact constant _
  · simp only [W_NK, if_neg (show r ≠ 0 by omega), if_neg h]
    exact embedded (leafEntry p _ _)

theorem dualSameNK (x : Nodes) (j : ℕ) : dualWeight_NK (atNodes p x) j = dualWeight_NK p j := by
  unfold dualWeight_NK
  apply congrArg (algebraMap F G)
  apply Finset.sum_congr rfl
  intro k hk
  have hlt : k < 8 := Finset.mem_range.mp hk
  by_cases hz : k = 0
  · simp only [W_NK, if_pos hz, atNodes]
  · simp only [W_NK, if_neg hz, if_pos hlt, weights, shifted, atNodes]

theorem foldedEntryNK (r j : ℕ) : Entry (fun x => L_NK (atNodes p x) r j) := by
  by_cases a : r < 64
  · simp only [L_NK, if_pos a, atNodes]
    exact constant _
  by_cases b : r < 148
  · simp only [L_NK, if_neg a, if_pos b]
    by_cases h : j / 4 % 4 = (r - 64) % 4
    · simp only [if_pos h]
      obtain ⟨z, g, hg, hz⟩ := lifted (embedded (basisEntry ⟨((r - 64) / 4) % 21, by omega⟩ (4 * (j / 16))))
      refine ⟨p.alpha ^ (j % 4) * z, g, hg, fun x => ?_⟩
      simp only [atNodes, hz, mul_smul_comm]
    · simp only [if_neg h]; exact constant _
  · simp only [L_NK, if_neg a, if_neg b, dual_NK, dualSameNK]
    simp only [atNodes]
    exact constant _

attribute [local irreducible] column spareIndex W_NK L_NK

theorem traceNodeEntryNK (i : Fin 119) (j : Fin 220) :
    Entry (fun x => traceMatrixNK (atNodes p x) i j) := by
  simpa only [traceMatrixNK_eq_b3] using Fibre.trace p i j

theorem helperNodeEntryNK (i : Fin 254) (j : Fin 809) :
    Entry (fun x => helperMatrixNK (atNodes p x) i j) := by
  simp only [helperMatrixNK]
  split
  · exact lifted (weightEntryNK p _ _)
  · exact foldedEntryNK p _ _

theorem maskNodeEntryNK (i : Fin 92) (j : Fin 744) :
    Entry (fun x => maskW_NK (atNodes p x) i j) :=
  weightEntryNK p _ _

theorem directNodeEntryNK (i : Fin 416) (j : Fin 744) :
    Entry (fun x => directMatrixNK (atNodes p x) i j) := by
  simp only [directMatrixNK]
  split
  · exact weightEntryNK p _ _
  · obtain ⟨z, g, d, v⟩ := foldedEntryNK p ((i.val - 92) / 2) (column (fun t => !selected t) j.val)
    refine ⟨Fibre.Four.component (i.val % 2) z, g, d, fun x => ?_⟩
    simp only [← componentValue, v]
    exact map_smul ((Fibre.Four.component (i.val % 2)).restrictScalars M) _ _

def minorsNK (u : Points) : Prop :=
  Minor (traceMatrixNK u) 119 ∧ Minor (helperMatrixNK u) 209 ∧ Minor (maskW_NK u) 91

def allFourNK (u : Points) : Prop :=
  minorsNK u ∧ Minor (directMatrixNK u) 319

theorem testNodesNK (u : Nodes) (h : allFourNK (atNodes p u)) :
    ∃ f : Poly, f ≠ 0 ∧ f.totalDegree ≤ 188190 ∧
      ∀ x, eval x f ≠ 0 → allFourNK (atNodes p x) := by
  obtain ⟨g₁, hg₁, dg₁, eg₁⟩ := witness (fun x => traceMatrixNK (atNodes p x)) (traceNodeEntryNK p) u h.1.1
  obtain ⟨g₂, hg₂, dg₂, eg₂⟩ := witness (fun x => helperMatrixNK (atNodes p x)) (helperNodeEntryNK p) u h.1.2.1
  obtain ⟨g₃, hg₃, dg₃, eg₃⟩ := witness (fun x => maskW_NK (atNodes p x)) (maskNodeEntryNK p) u h.1.2.2
  obtain ⟨g₄, hg₄, dg₄, eg₄⟩ := witness (fun x => directMatrixNK (atNodes p x)) (directNodeEntryNK p) u h.2
  refine ⟨g₁ * g₂ * g₃ * g₄,
    mul_ne_zero (mul_ne_zero (mul_ne_zero hg₁ hg₂) hg₃) hg₄, ?_, ?_⟩
  · have d12 : (g₁ * g₂).totalDegree ≤ 119 * 255 + 209 * 255 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add dg₁ dg₂)
    have d123 : (g₁ * g₂ * g₃).totalDegree ≤ 119 * 255 + 209 * 255 + 91 * 255 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add d12 dg₃)
    have d1234 : (g₁ * g₂ * g₃ * g₄).totalDegree ≤
        119 * 255 + 209 * 255 + 91 * 255 + 319 * 255 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add d123 dg₄)
    exact d1234.trans (by decide)
  · intro x hx
    simp only [map_mul] at hx
    obtain ⟨h123, h4⟩ := mul_ne_zero_iff.mp hx
    obtain ⟨h12, h3⟩ := mul_ne_zero_iff.mp h123
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h12
    exact ⟨⟨eg₁ x h1, eg₂ x h2, eg₃ x h3⟩, eg₄ x h4⟩

variable (π : Equiv.Perm (Fin 21))
local notation "s" => atNodes p (p.node ∘ π)

theorem moveWNK (i j : ℕ) (hi : i < 92) :
    W_NK s i j = W_NK p (shift π 8 i) j := by
  by_cases hz : i = 0
  · subst hz
    simp only [shift, if_neg (by decide : ¬(8 ≤ 0 ∧ (0 : ℕ) < 8 + 84)), W_NK, if_true]
  · have hsh : shift π 8 i ≠ 0 := by
      unfold shift; split_ifs <;> omega
    rw [W_NK_eq_W_of_ne_zero _ _ _ hz, W_NK_eq_W_of_ne_zero _ _ _ hsh]
    exact moveW π p i j hi

theorem moveLNK (r j : ℕ) :
    L_NK s r j = L_NK p (shift π 64 r) j := by
  by_cases a : r < 64
  · simp only [shift, if_neg (by omega : ¬(64 ≤ r ∧ r < 64 + 84)), L_NK, if_pos a, atNodes]
  by_cases b : r < 148
  · have hsh : shift π 64 r = 64 + lane π (r - 64) := by
      simp [shift, not_lt.mp a, b]
    have hb := bounds π (r - 64)
    have hlt1 : ¬ shift π 64 r < 64 := by rw [hsh]; omega
    have hlt2 : shift π 64 r < 148 := by rw [hsh]; omega
    have heq : L_NK s r j = L s r j := by
      unfold L_NK L; simp only [if_neg a, if_pos b]
    have heq2 : L_NK p (shift π 64 r) j = L p (shift π 64 r) j := by
      unfold L_NK L; simp only [if_neg hlt1, if_pos hlt2]
    rw [heq, heq2]
    exact moveL π p r j
  · have hsh : shift π 64 r = r := by
      simp [shift, show ¬(64 ≤ r ∧ r < 64 + 84) by omega]
    rw [hsh]
    unfold L_NK
    simp only [if_neg a, if_neg b, dual_NK, dualSameNK p (p.node ∘ π)]
    simp only [atNodes]

theorem moveHelperNK (i : Fin 254) (j : Fin 809) :
    helperMatrixNK s i j = helperMatrixNK p (reindexH π i) j := by
  by_cases h : i.val < 92
  · simp only [helperMatrixNK, reindexH, if_pos h, if_pos (rowBound π 8 _ 92 (by decide) h),
      moveWNK p π _ _ h]
  · simp only [helperMatrixNK, reindexH, if_neg h,
      if_neg (show ¬ 92 + shift π 64 (i.val - 92) < 92 by omega),
      Nat.add_sub_cancel_left, moveLNK p π]

theorem moveDirectNK (i : Fin 416) (j : Fin 744) :
    directMatrixNK s i j = directMatrixNK p (Fibre.Four.reindex π i) j := by
  by_cases h : i.val < 92
  · simp only [directMatrixNK, Fibre.Four.reindex, if_pos h, if_pos (rowBound π 8 _ 92 (by decide) h),
      moveWNK p π _ _ h]
  · let k := shift π 64 ((i.val - 92) / 2)
    have h₁ : ¬ (92 + 2 * k + i.val % 2 < 92) := by omega
    have h₂ : (92 + 2 * k + i.val % 2 - 92) / 2 = k := by omega
    have h₃ : (92 + 2 * k + i.val % 2) % 2 = i.val % 2 := by omega
    unfold k at h₁ h₂ h₃
    simp only [directMatrixNK, Fibre.Four.reindex, if_neg h, if_neg h₁, h₂, h₃, moveLNK p π]

theorem reorderNK (h : allFourNK s) : allFourNK p := by
  refine ⟨⟨?_, moveMinor _ (moveHelperNK p π) h.1.2.1, ?_⟩, moveMinor _ (moveDirectNK p π) h.2⟩
  · refine moveMinor (fun i => ⟨shift π 35 i.val, rowBound π _ _ _ (by decide) i.isLt⟩) ?_ h.1.1
    intro i j
    rw [traceMatrixNK_eq_b3, traceMatrixNK_eq_b3]
    simp only [traceMatrix, moveTrace]
  · refine moveMinor (fun i => ⟨shift π 8 i.val, rowBound π _ _ _ (by decide) i.isLt⟩) ?_ h.1.2.2
    intro i j
    exact moveWNK p π i.val _ i.isLt

end LineNodes

#print axioms wEntryNK
#print axioms maskPolynomialNK
#print axioms helperPolynomialNK
#print axioms directPolynomialNK
#print axioms testNodesNK
#print axioms reorderNK

end V2.NKWallet.Mask.DegreeNK
