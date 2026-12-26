import P7.Air

noncomputable section
namespace V2.Sound.IOP.Payment
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

abbrev Point := Fin 10 → F
def bitPoint (b : Bits) : Point := fun j => if b j then 1 else 0

/-- Each suffix occurs 2^n times when we sum over a full ten-bit word
after fixing its first n bits. -/
def splice (n : ℕ) (r : Point) (b : Bits) : Point :=
  fun j => if j.val < n then r j else bitPoint b j

def remainingSum (f : Point → F) (n : ℕ) (r : Point) :=
  (∑ b, f (splice n r b)) / 2^n

def flipAt (i : Fin 10) (b : Bits) := Function.update b i (!(b i))

theorem flipped (i : Fin 10) : Function.Involutive (flipAt i) := by
  intro b
  simp [flipAt]

theorem splitBit (i : Fin 10) (g : Bits → F) :
    (∑ b, g (Function.update b i false)) + (∑ b, g (Function.update b i true)) =
    2 * ∑ b, g b := by
  rw [two_mul]
  conv => rhs; rhs; rw [← Equiv.sum_comp ((flipped i).toPerm (flipAt i)) g]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  change _ = g b + g (Function.update b i (!(b i)))
  have eq := Function.update_eq_self i b
  cases he : b i <;> rw [he] at eq <;> simp [eq,add_comm]

theorem spliceUpdate (i : Fin 10) (r : Point) (b : Bits) (t : Bool) :
    splice (i.val+1) (Function.update r i (if t then 1 else 0)) b =
    splice i.val r (Function.update b i t) := by
  funext j
  by_cases h : j = i
  · subst j; simp [splice,bitPoint]
  · simp only [splice,bitPoint,Function.update_of_ne h,
      show (j.val < i.val+1) ↔ (j.val < i.val) by have := Fin.val_ne_of_ne h; omega]

theorem sumBoundary (i : Fin 10) (f : Point → F) (r : Point) :
    remainingSum f (i.val+1) (Function.update r i 0) +
      remainingSum f (i.val+1) (Function.update r i 1) = remainingSum f i.val r := by
  have h := splitBit i (fun b => f (splice i.val r b))
  simp only [← spliceUpdate,Bool.false_eq_true,if_false,if_true] at h
  rw [remainingSum,remainingSum,remainingSum,← add_div,h,pow_succ,mul_comm (2:F)]
  exact mul_div_mul_right _ _ (by simpa using characteristic 2 (by decide) (by decide))

def Degree (d : ℕ) (f : F → F) :=
  ∃ p : Short F d, ∀ x, p.val.eval x = f x

def Individual (f : Point → F) :=
  ∀ (r : Point) (i : Fin 10), Degree 27 (fun x => f (Function.update r i x))

variable {f : Point → F} (hf : Individual f)
include hf in
theorem sliceSum (i : Fin 10) (r : Point) :
    Degree 27 (fun t => remainingSum f (i.val+1) (Function.update r i t)) := by
  choose p hp using fun b => hf (splice i.val r b) i
  refine ⟨⟨(∑ b, (p b).val) * C ((2^(i.val+1))⁻¹),?_⟩,?_⟩
  · apply natDegree_mul_le.trans
    rw [natDegree_C,add_zero]
    exact natDegree_sum_le_of_forall_le _ _ (fun b _ => (p b).property)
  · intro t
    simp only [eval_mul,eval_finsetSum,eval_C,hp,remainingSum,div_eq_mul_inv]
    apply congrArg (· * (2^(i.val+1):F)⁻¹)
    apply sum_congr rfl
    intro b _
    apply congrArg f
    funext j
    by_cases h : j = i
    · subst j; simp [splice]
    · simp only [splice,Function.update_of_ne h,
        show (j.val < i.val+1) ↔ (j.val < i.val) by have := Fin.val_ne_of_ne h; omega]

def partialPoly (i : Fin 10) (r : Point) := (sliceSum hf i r).choose

theorem partialEval (i : Fin 10) (r : Point) (t : F) :
    (partialPoly hf i (prefixAt i r)).val.eval t =
    remainingSum f (i.val+1) (Function.update r i t) := by
  rw [partialPoly,(sliceSum hf i _).choose_spec]
  unfold remainingSum
  apply congrArg (· / (2^(i.val+1):F))
  apply sum_congr rfl
  intro b _
  apply congrArg f
  funext j
  by_cases h : j = i
  · subst j; simp [splice]
  · simp only [splice,Function.update_of_ne h]
    split
    · rename_i lt
      rw [prefixAt,earlier,dif_pos (show j < i by omega)]
      rfl
    · rfl

theorem partialChain (r : Point) :
    Chain (fun i => (partialPoly hf i (prefixAt i r)).val) r
      (∑ b, f (bitPoint b)) (f r) := by
  constructor
  · rw [boundary,partialEval,partialEval,sumBoundary]
    have h (b : Bits) : splice 0 r b = bitPoint b := funext fun j => if_neg (Nat.not_lt_zero _)
    simp [remainingSum,h]
  · intro i
    rw [boundary,partialEval,partialEval,sumBoundary,partialEval,Function.update_eq_self]
    rfl
  · rw [partialEval,Function.update_eq_self]
    have eq (b : Bits) : splice 10 r b = r :=
      funext fun j => if_pos j.isLt
    have two : (2:F) ≠ 0 := by simpa using characteristic 2 (by decide) (by decide)
    change remainingSum f 10 r = _
    simp only [remainingSum,eq,sum_const,card_univ,Bits,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ two)

#print axioms splitBit
#print axioms sumBoundary
#print axioms sliceSum
#print axioms partialEval
#print axioms partialChain
end V2.Sound.IOP.Payment
