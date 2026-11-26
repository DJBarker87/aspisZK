import AspisRR151Cells

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round151
attribute [local instance] Classical.propDecidable

/-- Named raw coordinates, answer alphabet on the left, coin alphabet on the right. -/
abbrev Alphabet (A K J₁ J₂ : Type) : J₁ ⊕ J₂ → Type
  | .inl _ => A
  | .inr _ => K
instance alphabetFinite {A K J₁ J₂ : Type} [Fintype A] [Fintype K] (j : J₁ ⊕ J₂) :
    Fintype (Alphabet A K J₁ J₂ j) := by cases j <;> assumption
instance alphabetNonempty {A K J₁ J₂ : Type} [Nonempty A] [Nonempty K] (j : J₁ ⊕ J₂) :
    Nonempty (Alphabet A K J₁ J₂ j) := by cases j <;> assumption
instance alphabetEquality {A K J₁ J₂ : Type} [DecidableEq A] [DecidableEq K] (j : J₁ ⊕ J₂) :
    DecidableEq (Alphabet A K J₁ J₂ j) := by cases j <;> assumption

def widths {J₁ J₂ : Type} (W₁ W₂ : Nat) : J₁ ⊕ J₂ → Nat
  | .inl _ => W₁
  | .inr _ => W₂

def leftCount {J₁ J₂ : Type} (s : Finset (J₁ ⊕ J₂)) : Nat := (s.filter (fun j => j.isLeft = true)).card
def rightCount {J₁ J₂ : Type} (s : Finset (J₁ ⊕ J₂)) : Nat := (s.filter (fun j => ¬j.isLeft)).card

/-- Maximum over actual samples; extension values off their class do not enter. -/
def maximumInventory {T J₁ J₂ : Type} [Fintype T]
    (actual : T → Finset (J₁ ⊕ J₂)) (left : Bool) : Nat :=
  Finset.univ.sup (fun u => if left then leftCount (actual u) else rightCount (actual u))

theorem actual_le_maximum {T J₁ J₂ : Type} [Fintype T]
    (actual : T → Finset (J₁ ⊕ J₂)) (u : T) :
    leftCount (actual u) ≤ maximumInventory actual true ∧
    rightCount (actual u) ≤ maximumInventory actual false := by
  constructor
  · change leftCount (actual u) ≤ Finset.univ.sup (fun v => leftCount (actual v))
    exact Finset.le_sup (f := fun v : T => leftCount (actual v)) (Finset.mem_univ u)
  · change rightCount (actual u) ≤ Finset.univ.sup (fun v => rightCount (actual v))
    exact Finset.le_sup (f := fun v : T => rightCount (actual v)) (Finset.mem_univ u)

theorem inventory_two {A K J₁ J₂ : Type} [Fintype A] [Fintype K]
    [Fintype J₁] [Fintype J₂] [DecidableEq J₁] [DecidableEq J₂]
    (s : Finset (J₁ ⊕ J₂)) (B₁ B₂ W₁ W₂ : Nat)
    (cap₁ : leftCount s ≤ B₁) (cap₂ : rightCount s ≤ B₂)
    (range₁ : W₁ < Fintype.card A) (range₂ : W₂ < Fintype.card K) :
    (∑ j ∈ s, (widths W₁ W₂ j:ℚ) /
      (Fintype.card (Alphabet A K J₁ J₂ j)-(widths W₁ W₂ j:ℚ))) ≤
      (W₁:ℚ)*B₁/(Fintype.card A-(W₁:ℚ)) + (W₂:ℚ)*B₂/(Fintype.card K-(W₂:ℚ)) := by
  let a : ℚ := W₁/(Fintype.card A-(W₁:ℚ))
  let k : ℚ := W₂/(Fintype.card K-(W₂:ℚ))
  have nn₁ : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast range₁.le))
  have nn₂ : 0 ≤ k := div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast range₂.le))
  have eq (j : J₁ ⊕ J₂) : (widths W₁ W₂ j:ℚ) /
      (Fintype.card (Alphabet A K J₁ J₂ j)-(widths W₁ W₂ j:ℚ)) =
      if j.isLeft then a else k := by cases j <;> rfl
  simp_rw [eq]
  have sum : (∑ j ∈ s, if j.isLeft then a else k) = (leftCount s:ℚ)*a + (rightCount s:ℚ)*k := by
    rw [Finset.sum_ite]
    simp [leftCount,rightCount]
  rw [sum]
  have h := add_le_add (mul_le_mul_of_nonneg_right (show (leftCount s:ℚ) ≤ (B₁:ℚ) by exact_mod_cast cap₁) nn₁)
    (mul_le_mul_of_nonneg_right (show (rightCount s:ℚ) ≤ (B₂:ℚ) by exact_mod_cast cap₂) nn₂)
  convert h using 1 <;> dsimp [a,k] <;> ring

#print axioms actual_le_maximum
#print axioms inventory_two
end AspisRR.Round151
