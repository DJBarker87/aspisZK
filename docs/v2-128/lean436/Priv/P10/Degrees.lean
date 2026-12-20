import Priv.P10.Tests

noncomputable section
namespace V2.ZK.Concrete.Fibre
open Sound Sound.RO Honest.Trial MvPolynomial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
variable {e : Fin orderF ≃ F} {I : Type} [Fintype I]
theorem Form.weighted (u : Inputs → I → F) (a : I → ℕ)
    (h : ∀ i, Form e (fun w => u w i) (a i)) :
    Form e (fun w => ∏ i, u w i) (∑ i, a i) := by
  choose p d v using h
  exact ⟨∏ i, p i,(totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => d i),
    fun x hx => by simp only [map_prod,fun i => v i x hx]⟩

def rowCost (r : ℕ) :=
  if r = 1 then 55 else if r < 3 then 10 else if r = 3 then 27 else 1024

variable (e)
local notation "p" => point e

theorem successor (i : Fin 10) :
    Form e (fun w => shifted (p w) 1 i) (10-i.val) := by
  let d := fun j : Fin 10 => if i < j then 1 else 0
  have size : ∑ j, d j = 9-i.val := by
    unfold d
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    have h : Finset.univ.filter (fun j => i < j) = Finset.Ioi i := by ext; simp
    rw [h,Fin.card_Ioi]
  have x := coordinate e i
  have y : Form e (fun w => ∏ j : Fin 10, if i < j then (p w).x j else 1) (9-i.val) := by
    rw [← size]
    apply Form.weighted
    intro j
    unfold d
    split
    · exact coordinate e j
    · exact Form.const 1
  simp only [shifted,if_neg (by decide : (1:ℕ) ≠ 0),if_true]
  exact ((x.add y).sub (((Form.const (a := 0) 2).mul x).mul y)).mono (by omega)

theorem sharp (r j : ℕ) (lt : r < 7) :
    Form e (fun w => scale (p w) (r+1) * weights (p w) r j) (rowCost r) := by
  by_cases hi : 4 ≤ r
  · simp only [scale,if_pos (show 5 ≤ r+1 ∧ r+1 < 8 by omega),Nat.add_sub_cancel,
        rowCost,if_neg (show r ≠ 1 by omega),if_neg (show ¬r < 3 by omega),
        if_neg (show r ≠ 3 by omega)]
    exact circleForm e _ _ hi
  simp only [scale,if_neg (show ¬(5 ≤ r+1 ∧ r+1 < 8) by omega),one_mul,weights,rowCost]
  by_cases h : r = 1
  · subst r
    simp only [if_true,if_pos (by decide : (1:ℕ) < 3)]
    have size : ∑ i : Fin 10, (10-i.val) = 55 := by decide
    rw [← size]
    apply Form.weighted
    intro i
    split
    · exact successor e i
    · exact ((Form.const (a := 0) 1).sub (successor e i)).mono (by omega)
  simp only [if_neg h]
  by_cases b : r < 3
  · simp only [if_pos b]
    apply Form.prod (a := 1)
    intro i
    have v : Form e (fun w => shifted (p w) r i) 1 := by
      simp only [shifted,if_neg h]
      split
      · exact coordinate e _
      split
      · exact (Form.const (a := 0) 1).sub (coordinate e _)
      · exact coordinate e _
    split
    · exact v
    · exact (Form.const (a := 0) 1).sub v
  simp only [if_neg b,if_pos (show r = 3 by omega)]
  apply Form.sum
  intro i
  apply Form.sum
  intro k
  split
  · exact ((coordinate e i).pow k.val).mono (by omega)
  · exact Form.const 0
#print axioms successor
#print axioms sharp
end V2.ZK.Concrete.Fibre
